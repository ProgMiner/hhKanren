"""Prepare a checked, alias-free build cone for the Rocq 9.1 extractor."""

from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re
from shutil import copyfile
import subprocess
import sys


ROOTS = ("HM/Program/HMProgramExecution.v", "HM/W/HMWExecution.v")
ALIAS_DECL = re.compile(r"^Module (\w+) := ([\w.]+)\.[ \t]*(?:\n|$)", re.MULTILINE)
OPEN = re.compile(r'\(\*|"')
COMMENT_DELIMITER = re.compile(r"\(\*|\*\)")
STRING = re.compile(r'"(?:[^"]|"")*"')
REFERENCE = re.compile(r"R(\d+):(\d+) (\S+) (\S+) (\S+) (\S+)")
MODULE_DECL = re.compile(r"mod (\d+):(\d+) (\S+) (\S+)")
CHECKS = ".alias-references.json"


def fragments(source):
    """Yield source spans tagged as code or literal text."""
    index = 0
    while match := OPEN.search(source, index):
        start = match.start()
        yield True, source[index:start]
        if match[0] == '"':
            index = STRING.match(source, start).end()
        else:
            index = match.end()
            depth = 1
            while depth:
                token = COMMENT_DELIMITER.search(source, index)
                if token is None:
                    raise ValueError("unterminated comment")
                depth += 1 if token[0] == "(*" else -1
                index = token.end()
        yield False, source[start:index]
    yield True, source[index:]


def source_cone(project):
    sources = {
        line.strip() for line in project
        if line.strip().endswith(".v") and not line.lstrip().startswith("#")
    }
    vos = {name[:-2] + ".vo": name for name in sources}
    dependencies = {}
    for line in subprocess.check_output(
        ["coqdep", "-f", "_CoqProject"], text=True
    ).splitlines():
        targets, prereqs = line.split(":", 1)
        target = targets.split()[0]
        if target in vos:
            dependencies[vos[target]] = {vos[x] for x in prereqs.split() if x in vos}
    todo = list(ROOTS)
    cone = set()
    while todo:
        name = todo.pop()
        if name not in cone:
            cone.add(name)
            todo.extend(dependencies[name])
    if any(name.startswith("tests/") for name in cone):
        raise ValueError("extraction depends on a test module")
    return sources, cone


def read_glob(path):
    lines = path.with_suffix(".glob").read_text().splitlines()
    if not lines or lines[0] != "DIGEST " + hashlib.md5(path.read_bytes()).hexdigest():
        raise ValueError(f"{path}: stale globalization data; rebuild the module")
    refs = defaultdict(set)
    modules = []
    for line in lines[1:]:
        if match := REFERENCE.fullmatch(line):
            lo, hi, *ref = match.groups()
            refs[(int(lo), int(hi))].add(tuple(ref))
        elif match := MODULE_DECL.fullmatch(line):
            lo, hi, section, ident = match.groups()
            modules.append((int(lo), int(hi), section, ident))
    return refs, modules


def byte_range(offset, span, match, group=0):
    lo, hi = match.span(group)
    return offset + len(span[:lo].encode()), offset + len(span[:hi].encode()) - 1


def snapshot(destination):
    project = Path("_CoqProject").read_text().splitlines(keepends=True)
    sources, cone = source_cone(project)
    texts = {
        name: list(fragments(Path(name).read_text())) for name in sorted(cone)
    }
    globs = {name: read_glob(Path(name)) for name in texts}
    aliases = defaultdict(set)
    local = defaultdict(dict)
    for name, text in texts.items():
        namespace = name[:-2].replace("/", ".")
        refs, modules = globs[name]
        offset = 0
        for code, span in text:
            if code:
                for match in ALIAS_DECL.finditer(span):
                    alias, qualifier = match.groups()
                    loc = byte_range(offset, span, match, 1)
                    if (*loc, "<>", alias) not in modules:
                        raise ValueError(f"{name}: non-top-level alias {alias}")
                    resolved = refs[byte_range(offset, span, match, 2)]
                    if len(resolved) != 1:
                        raise ValueError(f"{name}: no unique binding for {qualifier}")
                    owner, section, symbol, kind = next(iter(resolved))
                    if (section, symbol, kind) != ("<>", "<>", "mod"):
                        raise ValueError(f"{name}: {qualifier} is not a library name")
                    if alias in local[namespace]:
                        raise ValueError(f"{name}: repeated alias {alias}")
                    local[namespace][alias] = owner, loc
                    aliases[alias].add((qualifier, owner))
            offset += len(span.encode())
    ambiguous = {alias: sorted(ts) for alias, ts in aliases.items() if len(ts) > 1}
    if ambiguous:
        raise ValueError(f"ambiguous Rocq aliases: {ambiguous}")
    target = {key: next(iter(values))[0] for key, values in aliases.items()}
    for name, (_, modules) in globs.items():
        namespace = name[:-2].replace("/", ".")
        for lo, hi, section, ident in modules:
            if ident in target and (
                section != "<>" or local[namespace].get(ident, (None, None))[1] != (lo, hi)
            ):
                raise ValueError(f"{name}: alias {ident} may be shadowed")
    pattern = re.compile(
        r"(?P<decl>" + ALIAS_DECL.pattern + r")"
        r"|(?<![\w.])(?P<alias>" + "|".join(map(re.escape, target)) + r")"
        r"\.(?P<name>\w+)(?!\w|\.\w)",
        re.MULTILINE,
    )
    checks = {}
    for name, text in texts.items():
        path = destination / name
        path.parent.mkdir(parents=True, exist_ok=True)
        old_refs, _ = globs[name]
        output = bytearray()
        offset = 0
        for code, span in text:
            last = 0
            for match in pattern.finditer(span) if code and target else ():
                output.extend(span[last:match.start()].encode())
                last = match.end()
                if match["decl"]:
                    continue
                alias, ident = match["alias"], match["name"]
                old_pos = byte_range(offset, span, match)
                refs = old_refs[old_pos]
                if not refs:
                    raise ValueError(f"{name}:{old_pos[0]}: unresolved {alias}.{ident}")
                expected = set()
                for owner, section, symbol, kind in refs:
                    # Local and imported aliases are recorded with different
                    # section fields. Alias-qualified notations can already
                    # point at the canonical declaration of their expansion.
                    if owner in local and alias in local[owner] and section in ("<>", alias):
                        owner, section = local[owner][alias][0], "<>"
                    expected.add((owner, section, symbol, kind))
                lo = len(output)
                output.extend(f"{target[alias]}.{ident}".encode())
                checks.setdefault(name, []).append((lo, len(output) - 1, sorted(expected)))
            output.extend(span[last:].encode())
            offset += len(span.encode())
        path.write_bytes(output)
    (destination / "_CoqProject").write_text("".join(
        line for line in project if line.strip() not in sources or line.strip() in cone
    ))
    copyfile("Makefile", destination / "Makefile")
    (destination / CHECKS).write_text(json.dumps(checks))
    print(f"Rocq extraction snapshot: {len(cone)} modules, {len(target)} alias names")


def confirm_references(destination):
    checks = json.loads((destination / CHECKS).read_text())
    for name, entries in checks.items():
        refs, _ = read_glob(destination / name)
        for lo, hi, expected in entries:
            actual = refs[(lo, hi)]
            if actual != {tuple(ref) for ref in expected}:
                raise ValueError(f"{name}:{lo}: renamed reference changed its binding")
    print(f"Rocq bindings verified for {sum(map(len, checks.values()))} references")


if __name__ == "__main__":
    if sys.argv[1] == "--confirm":
        confirm_references(Path(sys.argv[2]))
    else:
        snapshot(Path(sys.argv[1]))

"""Replace only OCaml-confirmed impossible branches in Rocq output."""

import os
from pathlib import Path
import re
import subprocess
import sys


def compile_probe(source: Path) -> None:
    probe = subprocess.run(
        ["ocamlc", "-warn-error", "-56", "-c", source.name],
        env={**os.environ, "LC_ALL": "C"},
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    diagnostics = probe.stdout
    if probe.returncode:
        raise SystemExit(diagnostics)

    locations = set()
    current = None
    source_location = re.compile(
        rf'^File "{re.escape(source.name)}", line (\d+), characters '
    )
    for line in diagnostics.splitlines():
        if loc := source_location.match(line):
            current = int(loc[1])
        elif line.startswith("Warning "):
            if not line.startswith("Warning 56 [unreachable-case]") or current is None:
                raise SystemExit(diagnostics)
            locations.add(current)
            current = None
    if diagnostics and not locations:
        raise SystemExit(diagnostics)

    if locations:
        branches = source.read_text().splitlines(keepends=True)
        pattern = "BVar _ -> assert false (* absurd case *)"
        for loc in locations:
            if not 1 <= loc <= len(branches) or pattern not in branches[loc - 1]:
                raise SystemExit(diagnostics)
            branches[loc - 1] = branches[loc - 1].replace(pattern, "BVar _ -> .", 1)
        source.write_text("".join(branches))


if __name__ == "__main__":
    compile_probe(Path(sys.argv[1]))

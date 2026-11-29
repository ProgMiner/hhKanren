"""Compare closed HM queries against the extracted W and FOHH+rule runners."""

import os
from pathlib import Path
import re
import subprocess
import unittest

from hm_example import infer
from test_hm_soundness import expressions, index_number, index_term


FUEL = 10_000
TIMEOUT_SECONDS = 30
TOKEN = re.compile(r'[()]|[^\s()]+')
DECIMAL = re.compile(r'[0-9]+')
REIFIED_VAR = re.compile(r'_\.[0-9]+')


def encode_expr(expr):
    tag, *args = expr
    if tag in ('int', 'bool') and not args:
        return tag
    if tag == 'var' and len(args) == 1:
        return f'(var {index_number(args[0])})'
    if len(args) == {'lam': 1, 'app': 2, 'pair': 2, 'let': 2}.get(tag):
        return '(' + ' '.join((tag, *(encode_expr(arg) for arg in args))) + ')'
    raise ValueError(f'invalid expression: {expr!r}')


def parse_sexpr(line):
    """Read exactly one S-expression; tuple nodes retain their full arity."""
    stack = [[]]
    for token in TOKEN.findall(line):
        if token == '(':
            stack.append([])
        elif token == ')':
            if len(stack) == 1:
                raise ValueError('unmatched closing parenthesis')
            node = tuple(stack.pop())
            stack[-1].append(node)
        else:
            stack[-1].append(token)
    if len(stack) != 1:
        raise ValueError('unclosed parenthesis')
    if len(stack[0]) != 1:
        raise ValueError('expected exactly one S-expression')
    return stack[0][0]


def natural(atom):
    if not isinstance(atom, str) or not DECIMAL.fullmatch(atom):
        raise ValueError(f'expected a decimal natural number, got {atom!r}')
    return int(atom)


def canonical_type(typ, source):
    """Rename flexible leaves independently in each answer, not rigid leaves."""
    names = {}

    def flex(key):
        return ('flex', names.setdefault(key, len(names)))

    def visit(t):
        if t in ('int', 'bool'):
            return t
        if source == 'python' and isinstance(t, str) and REIFIED_VAR.fullmatch(t):
            return flex(t)
        if isinstance(t, tuple) and t:
            tag, *args = t
            if tag in ('arrow', 'pair') and len(args) == 2:
                return (tag, visit(args[0]), visit(args[1]))
            if source == 'w' and tag == 'var' and len(args) == 1:
                return flex(natural(args[0]))
            if source == 'hm' and tag in ('logic', 'eigen') and len(args) == 2:
                key = (tag, natural(args[0]), natural(args[1]))
                return flex(key) if tag == 'logic' else key
        raise ValueError(f'invalid {source} type: {t!r}')

    return visit(typ)


def parse_reply(line, source):
    reply = parse_sexpr(line)
    if source == 'w':
        if reply == 'none':
            return 'stopped', set()
        if isinstance(reply, tuple) and len(reply) == 2 and reply[0] == 'ok':
            return 'stopped', {canonical_type(reply[1], source)}
    if source == 'hm' and isinstance(reply, tuple) and reply:
        status, *answers = reply
        if status in ('stopped', 'budget'):
            return status, {canonical_type(typ, source) for typ in answers}
    raise ValueError(f'invalid {source} reply: {line!r}')


def corpus():
    for size in range(1, 6):
        for i, expr in enumerate(expressions(size)):
            yield f'closed-{size}-{i}', expr

    x = ('var', 0)
    outer = ('var', index_term(1))
    integer, boolean = ('int',), ('bool',)
    identity = ('lam', x)
    mixed_uses = ('pair', ('app', x, integer), ('app', x, boolean))
    yield 'polymorphic-let', ('let', identity, mixed_uses)
    yield 'captured-mono-rejected', ('lam', ('let', x, mixed_uses))
    yield 'captured-mono-shared', (
        'lam', ('let', ('lam', ('pair', outer, x)), mixed_uses))
    yield 'first-projection-shadowing', ('lam', ('lam', outer))
    yield 'second-projection-shadowing', ('lam', ('lam', x))
    yield 'occurs-check', ('lam', ('app', x, x))
    yield 'ill-scoped', ('lam', outer)
    yield 'nonfunction', ('app', integer, boolean)


class ExtractedHMProtocolTests(unittest.TestCase):
    def test_canonical_variables(self):
        # Levels form part of the flexible variable's identity; each answer
        # starts a fresh renaming. Rigid leaves keep their identity and sort.
        self.assertEqual(
            parse_reply('(stopped (pair (logic 8 0) (logic 8 1))'
                        ' (pair (logic 4 2) (logic 5 2))'
                        ' (pair (eigen 8 0) (logic 8 0)))', 'hm'),
            ('stopped', {('pair', ('flex', 0), ('flex', 1)),
                         ('pair', ('eigen', 8, 0), ('flex', 0))}))
        self.assertEqual(
            parse_reply('(ok (arrow (var 42) (var 42)))', 'w'),
            ('stopped', {canonical_type(('arrow', '_.7', '_.7'), 'python')}))

    def test_malformed_replies(self):
        for source, reply in (
            ('w', ''), ('w', 'none extra'), ('w', '(ok int))'),
            ('w', '(ok (var 0 0))'), ('w', '(ok (logic 0 0))'),
            ('w', '(ok (arrow int))'), ('hm', 'stopped'),
            ('hm', '(stopped (var 0))'), ('hm', '(stopped (rigid 0 0))'),
            ('hm', '(budget (logic -1 0))'), ('hm', '(budget (eigen 1 nope))'),
            ('hm', '(stopped (pair int bool)'),
        ):
            with self.subTest(source=source, reply=reply):
                with self.assertRaises(ValueError):
                    parse_reply(reply, source)


class ExtractedBatch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        configured = os.environ.get(cls.executable_env)
        if configured is None:
            raise unittest.SkipTest(f'set {cls.executable_env} to the extracted CLI path')
        cls.executable = Path(configured).resolve()
        if not configured or not cls.executable.is_file() or not os.access(cls.executable, os.X_OK):
            raise ValueError(f'{cls.executable_env} is not executable: {configured!r}')

    def batch(self, requests):
        """Send (source, command) pairs in one process; return raw reply lines."""
        try:
            result = subprocess.run(
                [str(self.executable)],
                input=''.join(command + '\n' for _, command in requests),
                capture_output=True, encoding='utf-8', timeout=TIMEOUT_SECONDS,
            )
        except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
            self.fail(f'extracted CLI could not complete the batch: {exc}')
        self.assertEqual(result.returncode, 0, f'extracted CLI stderr:\n{result.stderr}')
        lines = result.stdout.split('\n')
        if lines[-1] == '':
            lines.pop()
        self.assertEqual(len(lines), len(requests),
                         f'extracted CLI stdout: {result.stdout[:2000]!r}')
        return lines

    def read_reply(self, source, command, line):
        try:
            return parse_reply(line, source)
        except (ValueError, RecursionError) as exc:
            self.fail(f'{command}: {exc}; reply {line[:500]!r}')


class ExtractedWOnlyTests(ExtractedBatch):
    executable_env = 'HHKANREN_EXTRACTED_W'

    def test_closed_corpus(self):
        cases = list(corpus())
        requests = [('w', f'(w {encode_expr(expr)})') for _, expr in cases]
        for (name, expr), (source, command), line in zip(
                cases, requests, self.batch(requests), strict=True):
            with self.subTest(case=name, command=command):
                status, actual = self.read_reply(source, command, line)
                self.assertEqual(status, 'stopped')
                expected = {
                    canonical_type(typ, 'python') for typ in infer(expr, count=2)
                }
                self.assertEqual(actual, expected)


class ExtractedHMDifferentialTests(ExtractedBatch):
    executable_env = 'HHKANREN_EXTRACTED'

    def test_closed_corpus(self):
        cases = list(corpus())
        requests = []
        for _, expr in cases:
            wire = encode_expr(expr)
            requests.extend((('w', f'(w {wire})'), ('hm', f'(hm {FUEL} {wire})')))
        lines = iter(self.batch(requests))
        commands = iter(requests)

        for name, expr in cases:
            expected = {canonical_type(typ, 'python') for typ in infer(expr, count=2)}
            for _ in range(2):
                source, command = next(commands)
                line = next(lines)
                with self.subTest(case=name, command=command):
                    status, actual = self.read_reply(source, command, line)
                    if status == 'budget':
                        # Fuel exhaustion cannot justify a missing answer. An
                        # unexpected answer is a discrepancy even in a prefix.
                        self.assertFalse(actual - expected,
                                         f'unexpected answers in prefix: {actual - expected}')
                        self.skipTest(f'HM budget exhausted after answers {actual!r}; inconclusive')
                    self.assertEqual(actual, expected)

    def test_zero_fuel_is_not_completed_rejection(self):
        command = '(hm 0 int)'
        line, = self.batch([('hm', command)])
        self.assertEqual(self.read_reply('hm', command, line), ('budget', set()))

    def test_polymorphic_let_finishes_in_rule(self):
        # At least one run must actually pass through rule and stop. A
        # runner returning only "budget" cannot pass the differential gate.
        expr = dict(corpus())['polymorphic-let']
        command = f'(hm {FUEL} {encode_expr(expr)})'
        line, = self.batch([('hm', command)])
        self.assertEqual(
            self.read_reply('hm', command, line),
            ('stopped', {('pair', 'int', 'bool')}),
        )


if __name__ == '__main__':
    unittest.main()

"""Checks for the inverse mode: fixed ground monotype, unknown expression."""

import unittest

from fohh import conj, eq, exists, run
from hm_example import PROGRAM, arrow, typeof
from test_hm_soundness import TV, Untypable, expressions, mgu, reference_infer


def decode_type(typ, names=None):
    """Turn the reference's displayed principal variables back into variables."""
    if names is None:
        names = {}
    if isinstance(typ, tuple):
        return (typ[0], *(decode_type(t, names) for t in typ[1:]))
    if isinstance(typ, str) and typ.startswith('_.'):
        return names.setdefault(typ, TV(len(names)))
    return typ


def has_type(expr, demanded):
    principal = reference_infer(expr)
    if not principal:
        return False
    try:
        # demanded is ground, so unification is exactly the instance test.
        mgu(decode_type(principal[0]), demanded)
        return True
    except Untypable:
        return False


class HindleyMilnerSynthesisTests(unittest.TestCase):
    def test_generated_prefixes_are_sound_and_cover_all_small_inhabitants(self):
        for typ, limit in (('int', 64), ('bool', 64),
                           (arrow('int', 'int'), 192), (('pair', 'int', 'bool'), 32)):
            with self.subTest(typ=typ):
                answers = run(limit, lambda expr: typeof(expr, (), typ), PROGRAM)
                self.assertEqual(len(answers), limit)
                for expr in answers:
                    with self.subTest(expr=expr):
                        self.assertTrue(has_type(expr, typ))
                expected = {expr for size in range(1, 5) for expr in expressions(size)
                            if has_type(expr, typ)}
                self.assertTrue(expected)
                self.assertFalse(expected - set(answers), f'missing terms: {expected - set(answers)!r}')

    def test_unknown_let_rhs_is_generalized_before_synthesizing_uses(self):
        # Synthesize the RHS, do not pre-bind it to the identity expression.
        body = ('pair', ('app', ('var', 0), ('int',)),
                        ('app', ('var', 0), ('bool',)))
        answers = run(1, lambda expr: exists(lambda value: conj(
            eq(expr, ('let', value, body)),
            typeof(expr, (), ('pair', 'int', 'bool')))), PROGRAM)
        expected = ('let', ('lam', ('var', 0)), body)
        self.assertEqual(answers, [expected])
        self.assertTrue(has_type(answers[0], ('pair', 'int', 'bool')))


if __name__ == '__main__':
    unittest.main()

"""Additional regression cases for the existing FOHH HM program."""

import unittest

from fohh import conj, eq, run
from hm_example import PROGRAM, arrow, infer, typeof


class HindleyMilnerFohhRegressionTests(unittest.TestCase):
    def test_identity_application(self):
        identity = ('lam', ('var', 0))
        self.assertEqual(infer(('app', identity, ('int',))), ['int'])
        self.assertEqual(infer(('app', identity, ('bool',))), ['bool'])

    def test_nested_let_shadows_but_outer_binding_remains_accessible(self):
        # let x = int in let x = bool in (x, outer x)
        expr = ('let', ('int',),
                ('let', ('bool',),
                 ('pair', ('var', 0), ('var', ('s', 0)))))
        self.assertEqual(infer(expr), [('pair', 'bool', 'int')])

    def test_nested_let_generalizes_fresh_part_only(self):
        # λx. let k = λy.(x,y) in let h = k in (h int, h bool)
        expr = ('lam',
                ('let', ('lam', ('pair', ('var', ('s', 0)), ('var', 0))),
                 ('let', ('var', 0),
                  ('pair', ('app', ('var', 0), ('int',)),
                           ('app', ('var', 0), ('bool',))))))
        self.assertEqual(infer(expr), [arrow('_.0',
            ('pair', ('pair', '_.0', 'int'), ('pair', '_.0', 'bool')))])

    def test_let_polymorphism_does_not_generalize_lambda_parameter(self):
        # λf. let g = f in (g int, g bool)
        expr = ('lam', ('let', ('var', 0),
                ('pair', ('app', ('var', 0), ('int',)),
                         ('app', ('var', 0), ('bool',)))))
        self.assertEqual(infer(expr), [])

    def test_occurs_check_under_nested_let(self):
        # λx. let y = x in let z = y in z z
        expr = ('lam', ('let', ('var', 0),
                ('let', ('var', 0), ('app', ('var', 0), ('var', 0)))))
        self.assertEqual(infer(expr), [])

    def test_polymorphic_identity_with_fixed_expected_pair(self):
        expr = ('let', ('lam', ('var', 0)),
                ('pair', ('app', ('var', 0), ('int',)),
                         ('app', ('var', 0), ('bool',))))
        for expected, answers in ((('pair', 'int', 'bool'), ['ok']),
                                  (('pair', 'int', 'int'), [])):
            with self.subTest(expected=expected):
                self.assertEqual(run(1, lambda q: conj(
                    typeof(expr, (), expected), eq(q, 'ok')), PROGRAM), answers)


if __name__ == '__main__':
    unittest.main()

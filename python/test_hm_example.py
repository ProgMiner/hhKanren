import unittest
from hm_example import PROGRAM, arrow, infer, typeof
from fohh import conj, eq, run


class HindleyMilnerExampleTests(unittest.TestCase):
    def test_identity(self):
        self.assertEqual(infer(('lam', ('var', 0))), [('arrow', '_.0', '_.0')])

    def test_polymorphic_let(self):
        identity = ('lam', ('var', 0))
        expr = ('let', identity,
                ('pair', ('app', ('var', 0), ('int',)),
                         ('app', ('var', 0), ('bool',))))
        self.assertEqual(infer(expr), [('pair', 'int', 'bool')])

    def test_environment_variables_are_not_generalized(self):
        # λf. let g = f in (g int, g bool): f must have a single type.
        expr = ('lam', ('let', ('var', 0),
                ('pair', ('app', ('var', 0), ('int',)),
                         ('app', ('var', 0), ('bool',)))))
        self.assertEqual(infer(expr), [])

    def test_occurs_check_and_unbound_variable(self):
        self.assertEqual(infer(('lam', ('app', ('var', 0), ('var', 0)))), [])
        self.assertEqual(infer(('var', 0)), [])

    def test_shadowing_and_outer_reference(self):
        self.assertEqual(infer(('lam', ('lam', ('var', ('s', 0))))),
                         [('arrow', '_.0', ('arrow', '_.1', '_.0'))])
        self.assertEqual(infer(('lam', ('lam', ('var', 0)))),
                         [('arrow', '_.0', ('arrow', '_.1', '_.1'))])

    def test_unused_let_value_still_must_be_typable(self):
        bad = ('lam', ('app', ('var', 0), ('var', 0)))
        self.assertEqual(infer(('let', bad, ('int',))), [])

    def test_lambda_parameter_is_monomorphic(self):
        expr = ('lam', ('pair', ('app', ('var', 0), ('int',)),
                               ('app', ('var', 0), ('bool',))))
        self.assertEqual(infer(expr), [])

    def test_generalization_keeps_captured_type_but_quantifies_argument(self):
        # λx. let k = λy. (x,y) in (k int, k bool)
        expr = ('lam', ('let', ('lam', ('pair', ('var', ('s', 0)), ('var', 0))),
                ('pair', ('app', ('var', 0), ('int',)),
                         ('app', ('var', 0), ('bool',)))))
        self.assertEqual(infer(expr), [arrow('_.0',
            ('pair', ('pair', '_.0', 'int'), ('pair', '_.0', 'bool')))])

    def test_captured_type_is_not_freshened_with_quantified_argument(self):
        # λx. let k = λy. x in ((k int) int, (k bool) bool)
        # k's argument is polymorphic, but its result x is monomorphic.
        expr = ('lam', ('let', ('lam', ('var', ('s', 0))),
                ('pair', ('app', ('app', ('var', 0), ('int',)), ('int',)),
                         ('app', ('app', ('var', 0), ('bool',)), ('bool',)))))
        self.assertEqual(infer(expr), [])

    def test_environment_free_variables_are_computed_after_substitution(self):
        # λf. let g = f int in (g int, g bool)
        # Solving the RHS makes f : int -> a. Although a was fresh during
        # inference, it is now free in the substituted environment.
        expr = ('lam', ('let', ('app', ('var', 0), ('int',)),
                ('pair', ('app', ('var', 0), ('int',)),
                         ('app', ('var', 0), ('bool',)))))
        self.assertEqual(infer(expr), [])
        good = ('lam', ('let', ('app', ('var', 0), ('int',)),
                ('pair', ('var', 0), ('app', ('var', ('s', 0)), ('int',)))))
        self.assertEqual(infer(good), [arrow(arrow('int', '_.0'), ('pair', '_.0', '_.0'))])

    def test_free_variables_of_a_polymorphic_scheme_remain_shared(self):
        # λx. let k = λy. x in let h = k in (h int, h bool)
        expr = ('lam', ('let', ('lam', ('var', ('s', 0))),
                ('let', ('var', 0),
                 ('pair', ('app', ('var', 0), ('int',)),
                          ('app', ('var', 0), ('bool',))))))
        self.assertEqual(infer(expr), [arrow('_.0', ('pair', '_.0', '_.0'))])
        # Requiring the shared result to act at two different argument types
        # must still fail even after copying the polymorphic scheme.
        bad = ('lam', ('let', ('lam', ('var', ('s', 0))),
               ('let', ('var', 0),
                ('pair', ('app', ('app', ('var', 0), ('int',)), ('int',)),
                         ('app', ('app', ('var', 0), ('bool',)), ('bool',))))))
        self.assertEqual(infer(bad), [])

    def test_later_constraints_update_captured_types(self):
        # λx. let k = λy. x in (k int, x bool)
        expr = ('lam', ('let', ('lam', ('var', ('s', 0))),
                ('pair', ('app', ('var', 0), ('int',)),
                         ('app', ('var', ('s', 0)), ('bool',)))))
        captured = arrow('bool', '_.0')
        self.assertEqual(infer(expr), [arrow(captured, ('pair', captured, '_.0'))])

    def test_let_alias_is_instantiated_independently(self):
        identity = ('lam', ('var', 0))
        expr = ('let', identity, ('let', ('var', 0),
                ('pair', ('app', ('var', 0), ('int',)),
                         ('app', ('var', 0), ('bool',)))))
        self.assertEqual(infer(expr), [('pair', 'int', 'bool')])

    def test_pure_hm_generalizes_an_application_rhs(self):
        # let id = λx.x in let h = id id in (h int, h bool)
        # This is pure HM: no ML value restriction is imposed.
        expr = ('let', ('lam', ('var', 0)),
                ('let', ('app', ('var', 0), ('var', 0)),
                 ('pair', ('app', ('var', 0), ('int',)),
                          ('app', ('var', 0), ('bool',)))))
        self.assertEqual(infer(expr), [('pair', 'int', 'bool')])

    def test_shared_quantified_variable_stays_shared_within_an_instance(self):
        expr = ('let', ('lam', ('pair', ('var', 0), ('var', 0))),
                ('pair', ('app', ('var', 0), ('int',)),
                         ('app', ('var', 0), ('bool',))))
        self.assertEqual(infer(expr), [('pair', ('pair', 'int', 'int'), ('pair', 'bool', 'bool'))])

    def test_occurs_check_through_let_alias(self):
        expr = ('lam', ('let', ('var', 0), ('app', ('var', 0), ('var', 0))))
        self.assertEqual(infer(expr), [])

    def test_let_is_not_recursive_and_binding_does_not_escape(self):
        self.assertEqual(infer(('let', ('var', 0), ('int',))), [])
        self.assertEqual(infer(('pair', ('let', ('int',), ('var', 0)), ('var', 0))), [])
        self.assertEqual(infer(('lam', ('let', ('var', 0), ('var', 0)))),
                         [arrow('_.0', '_.0')])

    def test_one_principal_answer_represents_all_type_instances(self):
        identity = ('lam', ('var', 0))
        for expr in (identity, ('let', identity, ('var', 0))):
            with self.subTest(expr=expr):
                self.assertEqual(infer(expr, count=2), [arrow('_.0', '_.0')])
                for demanded in (arrow('int', 'int'), arrow('bool', 'bool'),
                                 arrow(arrow('int', 'bool'), arrow('int', 'bool'))):
                    with self.subTest(demanded=demanded):
                        self.assertEqual(run(1, lambda q:
                            conj(typeof(expr, (), demanded), eq(q, 'ok')), PROGRAM), ['ok'])
                self.assertEqual(run(1, lambda q:
                    typeof(expr, (), arrow('int', 'bool')), PROGRAM), [])


if __name__ == '__main__':
    unittest.main()

import unittest
from fohh import (All, conj, Both, eq, exists, forall, implies, disj, Rule,
                  atom, predicate, run, rule, RuleDiagnostic, Conj, Eq, Exists, ForwardRule,
                  BoundVar, LogicVar, EigenVar)
from fohh.unification import unify


class FOHHTests(unittest.TestCase):
    def test_rule_generalizes_proved_goal_and_scopes_consequence(self):
        program = [All(lambda x: atom('p', x))]
        self.assertEqual(run(1, lambda q: exists(lambda x: rule(
            atom('p', x), lambda y: (atom('p', y), atom('cached', y)),
            conj(atom('cached', 'a'), atom('cached', 'b'), eq(q, 'ok')), arity=1)), program), ['ok'])
        self.assertEqual(run(1, lambda q: exists(lambda x: conj(rule(
            atom('p', x), lambda y: (atom('p', y), atom('cached', y)), conj(), arity=1),
            atom('cached', q))), program), [])

    def test_rule_context_and_unused_quantifier(self):
        self.assertEqual(run(1, lambda q: exists(lambda x: implies(atom('p', x), rule(
            atom('p', x), lambda y: (atom('p', y), atom('cached', y)),
            conj(atom('cached', 'a'), atom('cached', 'b')), arity=1)))), [])
        self.assertEqual(run(1, lambda q: exists(lambda x: rule(
            conj(), lambda: (conj(), atom('p', x)),
            conj(atom('p', 'a'), atom('p', 'b'))))), [])
        self.assertEqual(run(1, lambda q: rule(
            conj(), lambda x: (conj(), atom('p', x)),
            conj(atom('p', 'a'), atom('p', 'b')), arity=1)), ['_.0'])

    def test_rule_substitution_and_diagnostics(self):
        self.assertEqual(run(1, lambda q: exists(lambda x: rule(
            atom('p', x), lambda y: (atom('p', y), atom('cached', y)),
            atom('cached', q), arity=1)), [atom('p', 'a')]), ['a'])
        with self.assertRaises(RuleDiagnostic):
            run(1, lambda q: rule(atom('p', q), lambda: (atom('other', q), atom('x')), conj()))
        with self.assertRaises(RuleDiagnostic):
            run(1, lambda q: rule(lambda p, s, l: (s, None), lambda: (conj(), atom('x')), conj()))
        with self.assertRaises(RuleDiagnostic):
            run(1, lambda q: rule(conj(), lambda: (conj(), atom('x')), conj()),
                [Rule(lambda p, s, l: (s, None), atom('p'))])

    def test_rule_fair_answers_and_eigen_scope(self):
        self.assertEqual(run(2, lambda q: exists(lambda x: rule(
            atom('p', x), lambda y: (atom('p', y), atom('cached', y)),
            atom('cached', q), arity=1)), [atom('p', 'a'), atom('p', 'b')]), ['a', 'b'])
        self.assertEqual(run(1, lambda q: forall(lambda a: rule(
            atom('p', a), lambda y: (atom('p', y), atom('cached', y)),
            atom('cached', a), arity=1)), [All(lambda x: atom('p', x))]), ['_.0'])
        self.assertEqual(run(1, lambda q: forall(lambda a: rule(
            atom('p', a), lambda y: (atom('p', y), atom('cached', y)),
            atom('cached', q), arity=1)), [All(lambda x: atom('p', x))]), [])

    def test_eigen_identity_and_local_assumption(self):
        self.assertEqual(run(1, lambda q: forall(lambda a:
            implies(atom('p', a), atom('p', a)))), ['_.0'])

    def test_eigen_cannot_escape_directly_or_indirectly(self):
        self.assertEqual(run(1, lambda q: forall(lambda a: eq(q, a))), [])
        self.assertEqual(run(1, lambda q: forall(lambda a:
            exists(lambda x: conj(eq(q, ('f', x)), eq(x, a))))), [])
        self.assertEqual(run(1, lambda q: forall(lambda a:
            exists(lambda x: eq(x, a)))), ['_.0'])

    def test_occurs_check(self):
        self.assertEqual(run(1, lambda q: eq(q, ('f', q))), [])

    def test_local_scope(self):
        self.assertEqual(run(1, lambda q: implies(atom('p', 'a'), atom('p', q))), ['a'])
        self.assertEqual(run(1, lambda q: conj(
            implies(atom('p', 'a'), atom('p', 'a')), atom('p', q))), [])
        self.assertEqual(run(1, lambda q: implies(atom('p', 'a'), conj(
            implies(atom('p', 'b'), atom('p', 'b')), atom('p', q)))), ['a'])

    def test_quantified_rule_and_conjunction(self):
        program = [Both(atom('base', 'a'), All(lambda x:
            Rule(conj(atom('base', x), disj(atom('yes'), atom('no'))), atom('p', x)))),
            atom('yes')]
        self.assertEqual(run(2, lambda q: atom('p', q), program), ['a'])
        self.assertEqual(run(1, lambda q: implies(All(lambda x:
            Rule(atom('base', x), atom('p', x))), atom('p', q)),
            [atom('base', 'a')]), ['a'])

    def test_fresh_clause_instance_can_depend_on_eigen(self):
        program = [All(lambda x: atom('p', x))]
        self.assertEqual(run(1, lambda q: forall(lambda a: atom('p', a)), program), ['_.0'])

    def test_backchaining_body_has_local_context(self):
        program = [Rule(implies(atom('p', 'a'), atom('p', 'a')), atom('ok'))]
        self.assertEqual(run(1, lambda q: atom('ok'), program), ['_.0'])

    def test_fair_recursive_search(self):
        program = [All(lambda x: Rule(atom('p', x), atom('p', x))), atom('p', 'a')]
        self.assertEqual(run(1, lambda q: atom('p', q), program), ['a'])
        self.assertEqual(run(1, lambda q: disj(atom('p', q), eq(q, 'b')),
                             [program[0]]), ['b'])

    def test_answers_and_limits(self):
        self.assertEqual(run(2, lambda q: disj(eq(q, 'a'), eq(q, 'b'))), ['a', 'b'])
        self.assertEqual(run(0, lambda q: eq(q, 'a')), [])
        with self.assertRaises(ValueError):
            run(-1, lambda q: eq(q, 'a'))

    def test_variadic_combinators(self):
        self.assertEqual(run(1, lambda q: conj()), ['_.0'])
        self.assertEqual(run(1, lambda q: disj()), [])
        self.assertEqual(run(3, lambda q: disj(eq(q, 'a'), eq(q, 'b'), eq(q, 'c'))),
                         ['a', 'b', 'c'])
        self.assertEqual(run(1, lambda q: conj(eq(q, 'a'), eq(q, 'a'), eq(q, 'b'))), [])

    def test_recursive_relations_are_program_syntax(self):
        p = predicate('p')
        program = [All(lambda x: Rule(p(x), p(x))), p('a')]
        self.assertEqual(run(1, lambda q: p(q), program), ['a'])

    def test_goals_are_data(self):
        goal = conj(eq('a', 'a'), atom('p', 'a'))
        self.assertIsInstance(goal, Conj)
        self.assertFalse(callable(goal))
        self.assertIsInstance(goal.goals[0], Eq)
        self.assertFalse(callable(goal.goals[1]))
        quantified = exists(lambda x: atom('p', x))
        self.assertIsInstance(quantified, Exists)
        self.assertIsInstance(quantified.variable, BoundVar)
        self.assertNotIsInstance(quantified.variable, LogicVar)
        self.assertFalse(callable(quantified.body))
        clause = All(lambda x: atom('p', x))
        self.assertFalse(callable(clause.body))
        forward = rule(atom('p', 'a'), lambda x: (atom('p', x), atom('p', x)), conj(), arity=1)
        self.assertIsInstance(forward, ForwardRule)
        self.assertFalse(callable(forward.premise))

    def test_bound_variables_are_not_unification_variables(self):
        syntactic = BoundVar(1000000)
        self.assertIsNone(unify(syntactic, syntactic, {}))
        self.assertIsNone(unify(LogicVar(1000001, 0), ('f', syntactic), {}))

    def test_nested_binders_are_instantiated_without_capture(self):
        self.assertEqual(run(1, lambda q: exists(lambda x: exists(lambda y:
            conj(eq(x, 'a'), eq(y, 'b'), eq(q, (x, y)))))), [('a', 'b')])

    def test_constant_types_are_distinct(self):
        for left, right in ((True, 1), (False, 0), (1, 1.0)):
            with self.subTest(left=left, right=right):
                self.assertEqual(run(1, lambda q: conj(eq(q, left), eq(q, right))), [])
                self.assertEqual(run(1, lambda q: eq(('f', left), ('f', right))), [])
                self.assertEqual(run(1, lambda q: atom('p', right), [atom('p', left)]), [])
                with self.assertRaises(RuleDiagnostic):
                    run(1, lambda q: rule(atom('p', right),
                        lambda: (atom('p', left), atom('p', left)), conj()))
                with self.assertRaises(RuleDiagnostic):
                    run(1, lambda q: rule(atom('p', left, right),
                        lambda x: (atom('p', x, x), atom('p', x, x)), conj(), arity=1))

    def test_eigenparameters_are_rigid_and_distinct(self):
        self.assertEqual(run(1, lambda q: forall(lambda a: eq(a, 'a'))), [])
        self.assertEqual(run(1, lambda q: forall(lambda a:
            forall(lambda b: eq(a, b)))), [])
        self.assertEqual(run(1, lambda q: forall(lambda a:
            forall(lambda b: implies(atom('p', a), atom('p', b))))), [])

    def test_unification_accepts_only_first_order_terms(self):
        for invalid in ([], {}, object(), float('nan'), ('f', float('nan'))):
            with self.subTest(invalid=invalid):
                self.assertIsNone(unify(invalid, invalid, {}))
                self.assertIsNone(unify(LogicVar(1000020, 0), invalid, {}))
        for constant in ('a', b'a', 1, 1.0, True, None, float('inf')):
            with self.subTest(constant=constant):
                self.assertEqual(run(1, lambda q: eq(q, constant)), [constant])

    def test_quantifier_order_and_context_eigencondition(self):
        self.assertEqual(run(1, lambda q: exists(lambda x:
            forall(lambda a: eq(x, a)))), [])
        self.assertEqual(run(1, lambda q: forall(lambda a:
            exists(lambda x: eq(x, a)))), ['_.0'])
        self.assertEqual(run(1, lambda q: exists(lambda x:
            implies(atom('p', x), forall(lambda a: atom('p', a))))), [])
        self.assertEqual(run(1, lambda q: exists(lambda x:
            forall(lambda a: exists(lambda y:
                conj(eq(x, y), eq(y, a)))))), [])

    def test_occurs_check_through_aliases_and_failed_branches(self):
        self.assertEqual(run(1, lambda q: exists(lambda x:
            conj(eq(q, ('f', x)), eq(x, q)))), [])
        self.assertEqual(run(1, lambda q: disj(exists(lambda x:
            conj(eq(q, ('f', x)), eq(x, q))), eq(q, 'ok'))), ['ok'])
        original = {}
        x, y = LogicVar(1000010, 0), LogicVar(1000011, 1)
        self.assertIsNone(unify(x, (y, x), original))
        self.assertEqual(original, {})
        lowered = unify(x, ('f', y), original)
        self.assertIsNotNone(lowered)
        self.assertIsNone(unify(y, EigenVar(1000012, 1), lowered))
        self.assertIsNotNone(unify(y, 'a', lowered))

    def test_local_free_variable_is_shared_not_universally_quantified(self):
        self.assertEqual(run(1, lambda q: exists(lambda x:
            implies(atom('p', x), conj(atom('p', 'a'), atom('p', 'b'))))), [])
        self.assertEqual(run(1, lambda q:
            implies(All(lambda x: atom('p', x)),
                    conj(atom('p', 'a'), atom('p', 'b')))), ['_.0'])
        self.assertEqual(run(1, lambda q: disj(
            conj(implies(atom('p', 'a'), conj()), atom('p', q)), eq(q, 'ok'))), ['ok'])

    def test_rule_respects_context_after_substitution_and_inside_binders(self):
        # The identity forward lemma is valid without any extra assumptions.
        # Aliasing q with the context variable must not permit generalization.
        self.assertEqual(run(1, lambda q: exists(lambda x:
            implies(atom('p', x), rule(atom('p', q),
                lambda y: (atom('p', y), atom('p', y)),
                conj(atom('p', 'a'), atom('p', 'b')), arity=1)))), [])
        # The context variable occurs only in the body of a nested binder.
        self.assertEqual(run(1, lambda q: exists(lambda x:
            implies(All(lambda z: Rule(eq(z, x), atom('p', z))),
                rule(atom('p', q), lambda y: (atom('p', y), atom('p', y)),
                    conj(atom('p', 'a'), atom('p', 'b')), arity=1)))), [])

    def test_rule_generalizes_residual_variables_but_not_ground_structure(self):
        program = [All(lambda x: atom('p', ('f', x)))]
        forward = lambda y: (atom('p', y), atom('p', y))
        self.assertEqual(run(1, lambda q: exists(lambda x:
            rule(atom('p', x), forward,
                 conj(atom('p', ('f', 'a')), atom('p', ('f', 'b'))), arity=1)), program), ['_.0'])
        self.assertEqual(run(1, lambda q: exists(lambda x:
            rule(atom('p', x), forward, atom('p', 'a'), arity=1)), program), [])

    def test_rule_rejects_structural_matching_that_would_bind_the_goal(self):
        with self.assertRaises(RuleDiagnostic):
            run(1, lambda q: rule(atom('p', q),
                lambda x: (atom('p', ('f', x)), atom('p', ('f', x))), conj(), arity=1))

    def test_rule_forward_formula_is_a_local_assumption(self):
        # Declaratively true ∧ ((true => invented) => invented), not a proof
        # of invented alone. The forward assumption need not be derivable.
        self.assertEqual(run(1, lambda q: atom('invented')), [])
        self.assertEqual(run(1, lambda q: rule(conj(),
            lambda: (conj(), atom('invented')), atom('invented'))), ['_.0'])
        self.assertEqual(run(1, lambda q: implies(
            Rule(conj(), atom('invented')), atom('invented'))), ['_.0'])
        self.assertEqual(run(1, lambda q: conj(rule(conj(),
            lambda: (conj(), atom('invented')), atom('invented')),
            atom('invented'))), [])

    def test_rule_does_not_generalize_a_free_forward_assumption_variable(self):
        p, r = predicate('p'), predicate('r')
        program = [All(p)]
        # The old code derived forall x. r(x) from the local p(x) => r(x).
        self.assertEqual(run(1, lambda _: exists(lambda x: conj(
            rule(p(x), lambda: (p(x), r(x)), conj(r('a'), r('b'))),
            eq(x, 'a'))), program), [])
        # The local variable must remain shared with the query answer.
        self.assertEqual(run(1, lambda q:
            rule(p(q), lambda: (p(q), r(q)), r('a')), program), ['a'])
        self.assertEqual(run(1, lambda q: conj(
            rule(p(q), lambda: (p(q), r(q)), r('a')), eq(q, 'b')), program), [])

    def test_rule_protects_variables_captured_only_in_the_conclusion(self):
        p, r = predicate('p'), predicate('r')
        self.assertEqual(run(1, lambda q: rule(p(q),
            lambda t: (p(t), r(q)), conj(r('a'), r('b')), arity=1), [All(p)]), [])

    def test_rule_still_generalizes_explicit_forward_parameters(self):
        p, r = predicate('p'), predicate('r')
        self.assertEqual(run(1, lambda q: exists(lambda x: conj(
            rule(p(x), lambda t: (p(t), r(t)), conj(r('a'), r('b')), arity=1),
            eq(x, 'a'))), [All(p)]), ['_.0'])

    def test_rule_generalizes_only_the_independent_part_of_the_goal(self):
        p, r = predicate('p'), predicate('r')
        program = [All(lambda x: All(lambda y: p(x, y)))]
        self.assertEqual(run(1, lambda q: exists(lambda x: rule(p(q, x),
            lambda t: (p(q, t), r(q, t)),
            conj(r('a', 'left'), r('a', 'right')), arity=1)), program), ['a'])
        self.assertEqual(run(1, lambda q: exists(lambda x: rule(p(q, x),
            lambda t: (p(q, t), r(q, t)),
            conj(r('a', 'same'), r('b', 'same')), arity=1)), program), [])

    def test_rule_protects_residual_forward_variables_after_substitution(self):
        p, r = predicate('p'), predicate('r')
        for wrap in (lambda x: x, lambda x: ('f', x)):
            with self.subTest(a=wrap('a')):
                program = [All(lambda x: p(wrap(x)))]
                self.assertEqual(run(1, lambda q: exists(lambda captured: rule(
                    conj(eq(q, captured), p(q)),
                    lambda t: (conj(eq(t, captured), p(t)), r(captured)),
                    conj(r(wrap('a')), r(wrap('b'))), arity=1)), program), [])

    def test_rule_protects_captures_inside_nested_conclusion_binders(self):
        p, r = predicate('p'), predicate('r')
        self.assertEqual(run(1, lambda q: rule(p(q),
            lambda t: (p(t), All(lambda z: r(q, z))),
            conj(r('a', 'left'), r('a', 'right')), arity=1), [All(p)]), ['a'])
        self.assertEqual(run(1, lambda q: rule(p(q),
            lambda t: (p(t), All(lambda z: r(q, z))),
            conj(r('a', 'same'), r('b', 'same')), arity=1), [All(p)]), [])

    def test_rule_preserves_unused_forward_quantifiers_with_captures(self):
        p, r = predicate('p'), predicate('r')
        self.assertEqual(run(1, lambda q: rule(p(q),
            lambda t: (p(q), r(q, t)),
            conj(r('a', 'left'), r('a', 'right')), arity=1), [All(p)]), ['a'])


if __name__ == '__main__':
    unittest.main()

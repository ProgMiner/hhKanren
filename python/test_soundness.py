"""Bounded, independent Kripke-model checks (not a proof of soundness).

No production unification, substitution or search helpers are used by the
oracle. Programs are nonrecursive so every tested search is finite.
"""

from itertools import islice, product
import unittest

from fohh import (All, Atom, Both, BoundVar, Conj, Disj, Eq, Exists, Forall, ForwardRule,
                  Implies, LogicVar, Rule, atom, conj, disj, eq, exists,
                  forall, implies, rule, run)


def models():
    """All monotone unary p/r valuations on three small linear frames."""
    for domains in (((0, 1),), ((0, 1), (0, 1)), ((0, 1), (0, 1, 2))):
        atoms = tuple(product(('p', 'r'), domains[-1]))
        # A fact is either never true or becomes true at an available world.
        choices = [tuple(w for w, domain in enumerate(domains) if x in domain)
                   + (len(domains),) for _, x in atoms]
        for births in product(*choices):
            yield tuple((domain, frozenset(a for a, birth in zip(atoms, births)
                                          if birth <= w))
                        for w, domain in enumerate(domains))


def holds(formula, model, world=0, env=None):
    """Direct intuitionistic semantics, including future-world implication."""
    if env is None:
        env = {}

    def term(value):
        if isinstance(value, (LogicVar, BoundVar)):
            return env[value]
        return {'a': 0, 'b': 1}[value]

    if isinstance(formula, Atom):
        assert len(formula.args) == 1
        return (formula.name, term(formula.args[0])) in model[world][1]
    if isinstance(formula, Eq):
        return term(formula.left) == term(formula.right)
    if isinstance(formula, (Conj, Disj)):
        values = (holds(g, model, world, env) for g in formula.goals)
        return all(values) if isinstance(formula, Conj) else any(values)
    if isinstance(formula, Both):
        return holds(formula.left, model, world, env) and holds(formula.right, model, world, env)
    if isinstance(formula, ForwardRule):
        # Evaluate G ∧ ((forall X. GX => DX) => K) directly, independently
        # of the engine's matching and generalization implementation.
        def forward_holds(at):
            return all(not holds(formula.premise, model, future, local)
                       or holds(formula.conclusion, model, future, local)
                       for future in range(at, len(model))
                       for values in product(model[future][0], repeat=len(formula.variables))
                       for local in ({**env, **dict(zip(formula.variables, values))},))

        return holds(formula.goal, model, world, env) and all(
            not forward_holds(future) or holds(formula.continuation, model, future, env)
            for future in range(world, len(model)))
    if isinstance(formula, (All, Forall, Exists)):
        if isinstance(formula, Exists):
            return any(holds(formula.body, model, world, {**env, formula.variable: x})
                       for x in model[world][0])
        return all(holds(formula.body, model, future, {**env, formula.variable: x})
                   for future in range(world, len(model)) for x in model[future][0])
    if isinstance(formula, (Rule, Implies)):
        premise, conclusion = ((formula.body, formula.head) if isinstance(formula, Rule)
                               else (formula.clause, formula.goal))
        return all(not holds(premise, model, future, env)
                   or holds(conclusion, model, future, env)
                   for future in range(world, len(model)))
    raise AssertionError(f'unsupported oracle formula: {formula!r}')


def queries(q):
    basic = (conj(), disj(), atom('p', q), atom('r', q), eq(q, 'a'), eq(q, 'b'))
    yield from basic
    for left, right in product(basic, repeat=2):
        yield conj(left, right)
        yield disj(left, right)
    for goal in basic:
        yield implies(atom('p', q), goal)
        yield implies(Both(atom('p', 'a'), atom('p', q)), goal)
        yield implies(All(lambda x: atom('p', x)), goal)
        yield implies(All(lambda x: Rule(eq(x, q), atom('p', x))), goal)
        yield forall(lambda x: implies(atom('p', x), goal))
        yield exists(lambda x: implies(atom('p', x), goal))
    yield forall(lambda x: atom('p', x))
    yield exists(lambda x: atom('p', x))
    yield forall(lambda x: exists(lambda y: eq(x, y)))
    yield exists(lambda x: forall(lambda y: eq(x, y)))
    yield exists(lambda x: forall(lambda y: implies(atom('p', x), atom('p', y))))
    yield forall(lambda x: exists(lambda y: implies(atom('p', x), atom('p', y))))
    yield exists(lambda x: implies(atom('p', x), forall(lambda y: atom('p', y))))
    yield forall(lambda x: implies(atom('p', x), exists(lambda y: atom('p', y))))
    yield implies(All(lambda x: Rule(atom('p', x), atom('r', x))), atom('r', q))
    yield conj(implies(atom('p', q), atom('p', 'a')), atom('p', q))


def forward_queries(q):
    def p(x):
        return atom('p', x)

    def r(x):
        return atom('r', x)

    for tail in (r(q), r('a'), conj(r('a'), r('b')),
                 forall(lambda x: r(x)), conj(r(q), eq(q, 'a'))):
        yield rule(p(q), lambda: (p(q), r(q)), tail)
        yield rule(p(q), lambda t: (p(t), r(t)), tail, arity=1)
        yield rule(p(q), lambda t: (p(t), r(q)), tail, arity=1)
        yield rule(p(q), lambda: (p(q), All(lambda unused: r(q))), tail)
        yield rule(p(q), lambda t: (p(q), r(t)), tail, arity=1)
    yield exists(lambda x: conj(
        rule(p(x), lambda: (p(x), r(x)), conj(r('a'), r('b'))), eq(x, 'a')))
    yield conj(rule(p(q), lambda: (p(q), r(q)), r('a')), eq(q, 'b'))


class FiniteModelSoundnessTests(unittest.TestCase):
    def check_program(self, program, all_models, query_builder):
        satisfying = tuple(m for m in all_models if all(holds(d, m) for d in program))
        self.assertTrue(satisfying)
        # This variable never enters the engine; run supplies its own q.
        q = LogicVar(-1, 0)
        for index, goal in enumerate(query_builder(q)):
            answers = run(32, lambda fresh: next(islice(query_builder(fresh), index, None)), program)
            with self.subTest(program=program, goal=goal):
                for answer in set(answers):
                    for model in satisfying:
                        values = model[0][0] if answer == '_.0' else ({'a': 0, 'b': 1}[answer],)
                        for value in values:
                            if not holds(goal, model, env={q: value}):
                                self.fail(f'countermodel: {model!r}; answer={answer!r}; q={value}')

    def test_oracle_distinguishes_future_worlds_and_new_elements(self):
        # An implication cannot be judged only in the current world.
        future_fact = (((0, 1), frozenset()),
                       ((0, 1), frozenset({('p', 0)})))
        self.assertFalse(holds(implies(atom('p', 'a'), disj()), future_fact))
        # Checking a universal only over the initial domain is also invalid.
        growing = (((0, 1), frozenset({('p', 0), ('p', 1)})),
                   ((0, 1, 2), frozenset({('p', 0), ('p', 1)})))
        self.assertFalse(holds(forall(lambda x: atom('p', x)), growing))

    def test_answers_hold_in_all_small_kripke_models_of_program(self):
        programs = (
            (),
            (atom('p', 'a'),),
            (Both(atom('p', 'a'), atom('p', 'b')),),
            (All(lambda x: atom('p', x)),),
            (Rule(atom('p', 'a'), atom('r', 'b')),),
            (All(lambda x: Rule(atom('p', x), atom('r', x))),),
            (atom('p', 'a'), All(lambda x: Rule(atom('p', x), atom('r', x)))),
            (All(lambda x: Rule(disj(atom('p', x), eq(x, 'a')), atom('r', x))),),
        )
        all_models = tuple(models())
        self.assertEqual(len(all_models), 421)
        for program in programs:
            self.check_program(program, all_models, queries)

    def test_rule_answers_hold_in_all_small_kripke_models_of_program(self):
        all_models = tuple(models())
        for program in ((), (atom('p', 'a'),),
                        (All(lambda x: atom('p', x)),),
                        (atom('p', 'a'), atom('p', 'b'))):
            self.check_program(program, all_models, forward_queries)

    def test_rule_countermodel_and_local_assumption_semantics(self):
        p = lambda x: atom('p', x)
        r = lambda x: atom('r', x)
        counterexample = exists(lambda x: conj(
            rule(p(x), lambda: (p(x), r(x)), conj(r('a'), r('b'))), eq(x, 'a')))
        model = (((0, 1), frozenset({('p', 0), ('p', 1), ('r', 0)})),)
        self.assertTrue(holds(All(p), model))
        self.assertFalse(holds(counterexample, model))
        self.assertEqual(run(1, lambda _: counterexample, [All(p)]), [])
        tautology = rule(conj(), lambda: (conj(), r('a')), r('a'))
        self.assertTrue(all(holds(tautology, m) for m in models()))


if __name__ == '__main__':
    unittest.main()

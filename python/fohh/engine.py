from __future__ import annotations

from collections.abc import Callable, Sequence

from .formula import _free, _instantiate, _map_formula, _match
from .streams import bind, mplus
from .syntax import (All, Answer, Atom, Both, Clause, Conj, Disj, EigenVar, Eq,
                     Exists, Forall, ForwardRule, Goal, Implies, Rule,
                     RuleDiagnostic, Stream, Substitution, LogicVar, fresh_var)
from .unification import unify, walk
from .syntax import _ids


def backchain(clause: Clause, goal: Atom, program: tuple[Clause, ...],
              subst: Substitution, level: int) -> Stream:
    def step() -> Stream:
        if isinstance(clause, Both):
            return mplus(backchain(clause.left, goal, program, subst, level),
                         backchain(clause.right, goal, program, subst, level))
        if isinstance(clause, All):
            return backchain(_instantiate(clause.body, {clause.variable: fresh_var(level)}), goal, program, subst, level)
        if isinstance(clause, (Atom, Rule)):
            head = clause if isinstance(clause, Atom) else clause.head
            if not isinstance(head, Atom):
                raise TypeError('rule head must be an atom')
            if head.name != goal.name or len(head.args) != len(goal.args):
                return None
            result = unify(head.args, goal.args, subst)
            if result is None:
                return None
            if isinstance(clause, Atom):
                return (result, None)
            return prove(clause.body, program, result, level)
        raise TypeError(f'not a program formula: {clause!r}')
    return step


def _execute_rule(goal, binders, premise, conclusion, continuation, p, s, level):
    forward_body = (premise, conclusion)
    forward_bound = frozenset(binders)
    xs = tuple(fresh_var(level) for _ in binders)
    renaming = dict(zip(binders, xs))
    premise = _instantiate(premise, renaming)
    conclusion = _instantiate(conclusion, renaming)
    if not isinstance(conclusion, (Atom, Rule, All, Both)):
        raise RuleDiagnostic('forward conclusion must be a program clause')
    pattern = _map_formula(premise, s)
    target = _map_formula(goal, s)
    sigma = {}
    if not _match(pattern, target, set(xs), sigma):
        raise RuleDiagnostic('forward premise does not match the goal')

    def next_answer(theta):
        # Generalization is under the local assumption L = forall X. GX => DX.
        # Inspect theta L before sigma: matched X are bound in L, whereas
        # captured variables (including aliases created by proving G) are free.
        forward_free = _free(forward_body, theta, forward_bound)
        general = _free(goal, theta) - _free(p, theta) - forward_free
        remaining = set(xs) - set(sigma)
        derived = _map_formula(conclusion, {**sigma, **theta})
        quantified = tuple(sorted(general | remaining, key=lambda x: x.id))
        def close(i, replacements):
            if i == len(quantified):
                return _map_formula(derived, replacements)
            return All(lambda x: close(i + 1, {**replacements, quantified[i]: x}))
        return prove(continuation, (close(0, {}),) + p, theta, level)

    return bind(prove(goal, p, s, level), next_answer)


def prove(goal: Goal, program: tuple[Clause, ...], subst: Substitution, level: int) -> Stream:
    """Interpret one goal node, suspending recursive search."""
    def step() -> Stream:
        if isinstance(goal, Atom):
            stream: Stream = None
            for clause in reversed(program):
                stream = mplus(backchain(clause, goal, program, subst, level), stream)
            return stream
        if isinstance(goal, Eq):
            result = unify(goal.left, goal.right, subst)
            return None if result is None else (result, None)
        if isinstance(goal, Conj):
            stream = (subst, None)
            for g in goal.goals:
                stream = bind(stream, lambda s, g=g: prove(g, program, s, level))
            return stream
        if isinstance(goal, Disj):
            stream = None
            for g in reversed(goal.goals):
                stream = mplus(prove(g, program, subst, level), stream)
            return stream
        if isinstance(goal, Exists):
            return prove(_instantiate(goal.body, {goal.variable: fresh_var(level)}), program, subst, level)
        if isinstance(goal, Forall):
            return prove(_instantiate(goal.body, {goal.variable: EigenVar(next(_ids), level + 1)}), program, subst, level + 1)
        if isinstance(goal, Implies):
            return prove(goal.goal, (goal.clause,) + program, subst, level)
        if isinstance(goal, ForwardRule):
            return _execute_rule(goal.goal, goal.variables, goal.premise, goal.conclusion,
                                 goal.continuation, program, subst, level)
        raise TypeError(f'not a goal: {goal!r}')
    return step


def run(n: int, query: Callable[[LogicVar], Goal],
        program: Sequence[Clause] = ()) -> list[Answer]:
    """Return up to n reified answers to query(variable), in search order."""
    if n < 0:
        raise ValueError('n must be nonnegative')
    q = fresh_var(0)
    stream = prove(query(q), tuple(program), {}, 0)
    answers: list[Answer] = []
    while len(answers) < n:
        while callable(stream):
            stream = stream()
        if stream is None:
            break
        subst, stream = stream
        names: dict[LogicVar, str] = {}

        def reify(t: Term) -> Answer:
            t = walk(t, subst)
            if isinstance(t, LogicVar):
                if t not in names:
                    names[t] = f'_.{len(names)}'
                return names[t]
            if isinstance(t, tuple):
                return tuple(reify(x) for x in t)
            if isinstance(t, EigenVar):
                raise ValueError('eigenvariable escaped into an answer')
            return t
        answers.append(reify(q))
    return answers

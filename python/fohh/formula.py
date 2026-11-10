from __future__ import annotations

from .syntax import (All, Atom, Both, BoundVar, Conj, Disj, EigenVar, Eq, Exists, Forall,
                     ForwardRule, Implies, Rule, RuleDiagnostic, LogicVar, fresh_bound)
from .unification import same_term, walk


def _instantiate(value, bindings):
    """Replace explicitly selected syntactic binders by terms."""
    return _map_formula(value, {}, bindings=bindings)


def _map_formula(value, subst, bound=frozenset(), bindings=None):
    """Apply a logic substitution and optional capture-avoiding binder renaming."""
    if bindings is None:
        bindings = {}
    def visit(item, scope=bound, env=bindings):
        return _map_formula(item, subst, scope, env)
    if isinstance(value, BoundVar):
        return bindings.get(value, value) if value not in bound else value
    if isinstance(value, LogicVar):
        v = walk(value, subst)
        return v if v == value else visit(v)
    if isinstance(value, tuple):
        return tuple(visit(x) for x in value)
    if isinstance(value, Atom):
        return Atom(value.name, visit(value.args))
    if isinstance(value, Rule):
        return Rule(visit(value.body), visit(value.head))
    if isinstance(value, Both):
        return Both(visit(value.left), visit(value.right))
    if isinstance(value, All):
        return All(lambda x: visit(value.body, bound - {value.variable},
                                   {**bindings, value.variable: x}))
    if isinstance(value, ForwardRule):
        inner = bound | set(value.variables)
        return ForwardRule(visit(value.goal), value.variables,
            visit(value.premise, inner), visit(value.conclusion, inner),
            visit(value.continuation))
    if isinstance(value, (Exists, Forall)):
        variable = fresh_bound()
        body = visit(value.body, bound - {value.variable},
                     {**bindings, value.variable: variable})
        return type(value)(variable, body)
    if isinstance(value, Eq):
        return Eq(visit(value.left), visit(value.right))
    if isinstance(value, (Conj, Disj)):
        return type(value)(visit(value.goals))
    if isinstance(value, Implies):
        return Implies(visit(value.clause), visit(value.goal))
    if isinstance(value, (EigenVar, str, bytes, int, float, bool, type(None))):
        return value
    raise RuleDiagnostic(f'unsupported formula or term: {value!r}')


def _match(pattern, target, variables, result):
    """One-way first-order matching; only forward-quantified variables bind."""
    if isinstance(pattern, LogicVar) and pattern in variables:
        if pattern in result:
            return same_term(result[pattern], target)
        result[pattern] = target
        return True
    if isinstance(pattern, Atom) and isinstance(target, Atom):
        return pattern.name == target.name and _match(pattern.args, target.args, variables, result)
    if isinstance(pattern, (Exists, Forall, Implies, ForwardRule)) or isinstance(target, (Exists, Forall, Implies, ForwardRule)):
        raise RuleDiagnostic('matching quantified or implicational goals is not supported')
    if isinstance(pattern, Eq) and isinstance(target, Eq):
        return _match((pattern.left, pattern.right), (target.left, target.right), variables, result)
    if isinstance(pattern, (Conj, Disj)) and type(pattern) is type(target):
        return _match(pattern.goals, target.goals, variables, result)
    if isinstance(pattern, tuple) and isinstance(target, tuple):
        return len(pattern) == len(target) and all(_match(a, b, variables, result) for a, b in zip(pattern, target))
    return same_term(pattern, target)


def _free(value, subst, bound=frozenset()):
    if isinstance(value, BoundVar):
        if value in bound:
            return set()
        raise RuleDiagnostic(f'unbound syntactic variable: {value!r}')
    if isinstance(value, LogicVar):
        v = walk(value, subst)
        return {v} if v == value else _free(v, subst, bound)
    if isinstance(value, tuple):
        return set().union(*(_free(x, subst, bound) for x in value))
    if isinstance(value, Atom):
        return _free(value.args, subst, bound)
    if isinstance(value, Rule):
        return _free(value.body, subst, bound) | _free(value.head, subst, bound)
    if isinstance(value, Both):
        return _free(value.left, subst, bound) | _free(value.right, subst, bound)
    if isinstance(value, All):
        return _free(value.body, subst, bound | {value.variable})
    if isinstance(value, ForwardRule):
        return (_free(value.goal, subst, bound) | _free(value.continuation, subst, bound) |
                _free((value.premise, value.conclusion), subst, bound | set(value.variables)))
    if isinstance(value, (Exists, Forall)):
        return _free(value.body, subst, bound | {value.variable})
    if isinstance(value, Eq):
        return _free((value.left, value.right), subst, bound)
    if isinstance(value, (Conj, Disj)):
        return _free(value.goals, subst, bound)
    if isinstance(value, Implies):
        return _free((value.clause, value.goal), subst, bound)
    if isinstance(value, (EigenVar, str, bytes, int, float, bool, type(None))):
        return set()
    raise RuleDiagnostic(f'unsupported formula or term: {value!r}')

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from itertools import count
from typing import TypeAlias

@dataclass(frozen=True)
class LogicVar:
    id: int
    level: int


@dataclass(frozen=True)
class BoundVar:
    """A syntactic binder, never a unification variable."""
    id: int


@dataclass(frozen=True)
class EigenVar:
    id: int
    level: int


@dataclass(frozen=True)
class Atom:
    name: str
    args: tuple[Term, ...]


def atom(name: str, *args: Term) -> Atom:
    return Atom(name, args)


@dataclass(frozen=True)
class Rule:
    body: Goal
    head: Atom


@dataclass(frozen=True)
class All:
    variable: BoundVar
    body: Clause

    def __init__(self, body: Callable[[BoundVar], Clause]):
        variable = fresh_bound()
        object.__setattr__(self, 'variable', variable)
        object.__setattr__(self, 'body', body(variable))


@dataclass(frozen=True)
class Both:
    left: Clause
    right: Clause


@dataclass(frozen=True)
class Eq:
    left: Term
    right: Term


@dataclass(frozen=True)
class Conj:
    goals: tuple[Goal, ...]


@dataclass(frozen=True)
class Disj:
    goals: tuple[Goal, ...]


@dataclass(frozen=True)
class Exists:
    variable: BoundVar
    body: Goal


@dataclass(frozen=True)
class Forall:
    variable: BoundVar
    body: Goal


@dataclass(frozen=True)
class Implies:
    clause: Clause
    goal: Goal


@dataclass(frozen=True)
class ForwardRule:
    goal: Goal
    variables: tuple[BoundVar, ...]
    premise: Goal
    conclusion: Clause
    continuation: Goal


# Goals and program clauses are syntax trees.
Term: TypeAlias = BoundVar | LogicVar | EigenVar | str | bytes | int | float | bool | None | tuple['Term', ...]
Clause: TypeAlias = Atom | Rule | All | Both
Substitution: TypeAlias = dict[LogicVar, Term]
Stream: TypeAlias = tuple[Substitution, 'Stream'] | Callable[[], 'Stream'] | None
Goal: TypeAlias = Atom | Eq | Conj | Disj | Exists | Forall | Implies | ForwardRule
Answer: TypeAlias = str | bytes | int | float | bool | None | tuple['Answer', ...]

def predicate(name: str) -> Callable[..., Atom]:
    """Create a callable FOHH predicate, resolved against the current context."""
    def call(*args: Term) -> Atom:
        return atom(name, *args)
    return call


_ids = count()


def fresh_var(level: int) -> LogicVar:
    return LogicVar(next(_ids), level)


def fresh_bound() -> BoundVar:
    return BoundVar(next(_ids))


def eq(left: Term, right: Term) -> Goal:
    return Eq(left, right)


def conj(*goals: Goal) -> Goal:
    """Conjunction; with no arguments succeeds once."""
    return Conj(goals)


def disj(*goals: Goal) -> Goal:
    """Fair disjunction; with no arguments fails."""
    return Disj(goals)


def exists(body: Callable[[BoundVar], Goal]) -> Goal:
    variable = fresh_bound()
    return Exists(variable, body(variable))


def forall(body: Callable[[BoundVar], Goal]) -> Goal:
    variable = fresh_bound()
    return Forall(variable, body(variable))


def implies(clause: Clause, goal: Goal) -> Goal:
    return Implies(clause, goal)


class RuleDiagnostic(ValueError):
    """The forward step cannot be safely inspected or matched."""


def rule(goal: Goal, forward: Callable[..., tuple[Goal, Clause]], continuation: Goal,
         *, arity: int = 0) -> Goal:
    """Solve G and locally assume its forward consequence (paper §3.1).

    forward(*X) returns (GX, DX); arity specifies the number of ∀X binders.
    Declaratively: G ∧ ((∀X.(GX ⇒ DX)) ⇒ K). The forward formula is a
    local assumption, not a theorem the caller or interpreter must prove.
    Variables free in this assumption remain shared during generalization.
    """
    if arity < 0:
        raise ValueError('arity must be nonnegative')

    xs = tuple(fresh_bound() for _ in range(arity))
    premise, conclusion = forward(*xs)
    return ForwardRule(goal, xs, premise, conclusion, continuation)

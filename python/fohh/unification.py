from __future__ import annotations

from math import isnan

from .syntax import BoundVar, EigenVar, Substitution, Term, LogicVar, fresh_var


def same_term(left: Term, right: Term) -> bool:
    """Structural equality of typed terms, not Python's numeric coercion."""
    if type(left) is not type(right):
        return False
    if isinstance(left, tuple):
        return len(left) == len(right) and all(same_term(a, b) for a, b in zip(left, right))
    return left == right


def walk(term: Term, subst: Substitution) -> Term:
    while isinstance(term, LogicVar) and term in subst:
        term = subst[term]
    return term


def unify(left: Term, right: Term, subst: Substitution) -> Substitution | None:
    """Unify with occurs check and universe-level eigenvariable discipline."""
    subst = subst.copy()

    def check_term(term: Term) -> None:
        term = walk(term, subst)
        if isinstance(term, BoundVar):
            raise ValueError('uninstantiated syntactic variable')
        if isinstance(term, tuple):
            for item in term:
                check_term(item)
        elif not isinstance(term, (LogicVar, EigenVar)):
            if type(term) not in (str, bytes, int, float, bool, type(None)):
                raise ValueError('unsupported term')
            if isinstance(term, float) and isnan(term):
                raise ValueError('NaN is not a first-order constant')

    def bind(var: LogicVar, term: Term) -> None:
        # Lower every unbound variable in the term to var's universe. This is
        # essential when a compound term contains younger logic variables.
        def lower(t: Term) -> Term:
            t = walk(t, subst)
            if t == var:
                raise ValueError('occurs check')
            if isinstance(t, EigenVar):
                if t.level > var.level:
                    raise ValueError('eigenvariable escape')
                return t
            if isinstance(t, LogicVar):
                if t.level > var.level:
                    replacement = fresh_var(var.level)
                    subst[t] = replacement
                    return replacement
                return t
            if isinstance(t, tuple):
                return tuple(lower(x) for x in t)
            return t
        subst[var] = lower(term)

    def go(a: Term, b: Term) -> None:
        a, b = walk(a, subst), walk(b, subst)
        if same_term(a, b):
            return
        if isinstance(a, LogicVar):
            bind(a, b)
        elif isinstance(b, LogicVar):
            bind(b, a)
        elif isinstance(a, tuple) and isinstance(b, tuple) and len(a) == len(b):
            for x, y in zip(a, b):
                go(x, y)
        else:
            raise ValueError('mismatch')

    try:
        check_term(left)
        check_term(right)
        go(left, right)
        return subst
    except ValueError:
        return None

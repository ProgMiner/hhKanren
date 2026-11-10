"""First-order hereditary Harrop logic programming."""

from .syntax import (All, Answer, Atom, Both, BoundVar, Clause, Conj, Disj, EigenVar, Eq,
                     Exists, Forall, ForwardRule, Goal, Implies, Rule,
                     RuleDiagnostic, Stream, Substitution, Term, LogicVar, atom,
                     conj, disj, eq, exists, forall, implies, predicate, rule)
from .engine import run

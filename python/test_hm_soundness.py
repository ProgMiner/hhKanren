"""Differential checks against an independent, substitution-based Algorithm W.

The reference implementation deliberately does not use fohh's unification,
free-variable computation, generalization, or proof search.
"""

from dataclasses import dataclass
from functools import lru_cache
from itertools import count, product
import unittest

from hm_example import infer


class Untypable(Exception):
    pass


@dataclass(frozen=True)
class TV:
    number: int


@dataclass(frozen=True)
class Scheme:
    quantified: frozenset
    body: object


def apply(substitution, typ):
    if isinstance(typ, TV):
        return apply(substitution, substitution[typ]) if typ in substitution else typ
    if isinstance(typ, tuple):
        return (typ[0], *(apply(substitution, t) for t in typ[1:]))
    return typ


def ftv(typ):
    if isinstance(typ, TV):
        return {typ}
    if isinstance(typ, tuple):
        return set().union(*(ftv(t) for t in typ[1:]))
    return set()


def compose(after, before):
    return {**after, **{v: apply(after, t) for v, t in before.items()}}


def apply_env(substitution, env):
    return tuple(Scheme(s.quantified,
                        apply({v: t for v, t in substitution.items() if v not in s.quantified}, s.body))
                 for s in env)


def generalize(env, typ):
    environment_free = set().union(*(ftv(s.body) - s.quantified for s in env))
    return Scheme(frozenset(ftv(typ) - environment_free), typ)


def mgu(left, right):
    if left == right:
        return {}
    if isinstance(right, TV) and not isinstance(left, TV):
        return mgu(right, left)
    if isinstance(left, TV):
        if left in ftv(right):
            raise Untypable('infinite type')
        return {left: right}
    if (isinstance(left, tuple) and isinstance(right, tuple)
            and left[0] == right[0] and len(left) == len(right)):
        substitution = {}
        for a, b in zip(left[1:], right[1:]):
            substitution = compose(mgu(apply(substitution, a), apply(substitution, b)), substitution)
        return substitution
    raise Untypable('type constructors disagree')


def index_number(index):
    result = 0
    while isinstance(index, tuple) and len(index) == 2 and index[0] == 's':
        result += 1
        index = index[1]
    if type(index) is not int or index != 0:
        raise Untypable('invalid de Bruijn index')
    return result


def canonical_type(typ):
    names = {}

    def visit(t):
        if isinstance(t, TV):
            if t not in names:
                names[t] = f'_.{len(names)}'
            return names[t]
        if isinstance(t, tuple):
            return (t[0], *(visit(a) for a in t[1:]))
        return t

    return visit(typ)


def reference_infer(expr):
    ids = count()

    def fresh():
        return TV(next(ids))

    def w(expression, env):
        tag, *args = expression
        if tag in ('int', 'bool'):
            return {}, tag
        if tag == 'var':
            index = index_number(args[0])
            if index >= len(env):
                raise Untypable('unbound variable')
            scheme = env[index]
            renaming = {v: fresh() for v in sorted(scheme.quantified, key=lambda v: v.number)}
            return {}, apply(renaming, scheme.body)
        if tag == 'lam':
            parameter = fresh()
            substitution, result = w(args[0], (Scheme(frozenset(), parameter),) + env)
            return substitution, ('arrow', apply(substitution, parameter), result)
        if tag == 'app':
            s1, fun_type = w(args[0], env)
            s2, arg_type = w(args[1], apply_env(s1, env))
            result = fresh()
            s3 = mgu(apply(s2, fun_type), ('arrow', arg_type, result))
            return compose(s3, compose(s2, s1)), apply(s3, result)
        if tag == 'pair':
            s1, left_type = w(args[0], env)
            s2, right_type = w(args[1], apply_env(s1, env))
            return compose(s2, s1), ('pair', apply(s2, left_type), right_type)
        if tag == 'let':
            s1, value_type = w(args[0], env)
            updated_env = apply_env(s1, env)
            scheme = generalize(updated_env, value_type)
            s2, result = w(args[1], (scheme,) + updated_env)
            return compose(s2, s1), result
        raise Untypable('unknown expression')

    try:
        substitution, typ = w(expr, ())
        return [canonical_type(apply(substitution, typ))]
    except Untypable:
        return []


def index_term(number):
    result = 0
    for _ in range(number):
        result = ('s', result)
    return result


@lru_cache(maxsize=None)
def expressions(size, depth=0):
    """All well-scoped terms of exactly size AST nodes at binder depth."""
    if size == 1:
        return (('int',), ('bool',)) + tuple(('var', index_term(i)) for i in range(depth))
    result = [('lam', body) for body in expressions(size - 1, depth + 1)]
    for left_size in range(1, size - 1):
        right_size = size - 1 - left_size
        for left in expressions(left_size, depth):
            for right in expressions(right_size, depth):
                result.extend((('app', left, right), ('pair', left, right)))
            for body in expressions(right_size, depth + 1):
                result.append(('let', left, body))
    return tuple(result)


class AlgorithmWComparisonTests(unittest.TestCase):
    def test_reference_known_principal_types_and_rejections(self):
        identity = ('lam', ('var', 0))
        self.assertEqual(reference_infer(identity), [('arrow', '_.0', '_.0')])
        self.assertEqual(reference_infer(('lam', ('app', ('var', 0), ('var', 0)))), [])
        self.assertEqual(reference_infer(('var', 0)), [])
        self.assertEqual(reference_infer(('let', identity,
            ('pair', ('app', ('var', 0), ('int',)), ('app', ('var', 0), ('bool',))))),
            [('pair', 'int', 'bool')])

    def test_all_closed_terms_up_to_five_nodes(self):
        checked = 0
        for size in range(1, 6):
            for expr in expressions(size):
                checked += 1
                with self.subTest(expr=expr):
                    self.assertEqual(infer(expr), reference_infer(expr))
        self.assertEqual(checked, 534)

    def test_larger_polymorphic_lets_and_captured_environments(self):
        identity = ('lam', ('var', 0))
        closed_values = (
            identity,
            ('lam', ('pair', ('var', 0), ('var', 0))),
            ('lam', ('lam', ('var', ('s', 0)))),
            ('app', identity, identity),
        )
        captured_values = (
            ('var', 0),
            ('lam', ('var', ('s', 0))),
            ('app', ('var', 0), ('int',)),
            ('lam', ('pair', ('var', ('s', 0)), ('var', 0))),
        )
        uses = (('app', ('var', 0), ('int',)),
                ('app', ('var', 0), ('bool',)),
                ('app', ('var', 0), ('var', 0)))
        cases = []
        for left, right in product(uses, repeat=2):
            body = ('pair', left, right)
            cases.extend(('let', value, body) for value in closed_values)
            for value in captured_values:
                cases.append(('lam', ('let', value, body)))
                cases.append(('lam', ('let', value, ('let', ('var', 0), body))))
        self.assertEqual(len(cases), 108)
        for expr in cases:
            with self.subTest(expr=expr):
                self.assertEqual(infer(expr), reference_infer(expr))


if __name__ == '__main__':
    unittest.main()

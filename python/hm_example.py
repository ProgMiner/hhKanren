"""First-order relational ML type inference with let-polymorphism.

Expressions use de Bruijn indices: ('var', 0), ('var', ('s', 0)), ... .
Environments contain fresh eigenparameters, not types; local ``binding``
assumptions hold types, so rule can see free type variables in the context.

For a finite, closed, ground expression, infer returns its principal type;
displayed free type variables represent all instances, not extra answers.
With a fixed ground monotype, typeof can also enumerate closed inhabitants;
completeness concerns the unbounded fair stream, not a finite run limit.
This is pure rank-1 HM, without effects, a value restriction, or let-rec.
"""
from fohh import All, Rule, atom, conj, disj, eq, exists, forall, implies, rule, run


def typeof(expr, env, typ):
    return atom('hm.typeof', expr, env, typ)


def binding(name, typ):
    return atom('hm.binding', name, typ)


def lookup(index, env, name):
    return atom('hm.lookup', index, env, name)


def arrow(a, b):
    return ('arrow', a, b)


def cons(head, tail):
    return ('cons', head, tail)


PROGRAM = [
    All(lambda n: All(lambda rest: lookup(0, cons(n, rest), n))),
    All(lambda i: All(lambda n: All(lambda rest: All(lambda found:
        Rule(lookup(i, rest, found), lookup(('s', i), cons(n, rest), found)))))),
    All(lambda env: typeof(('int',), env, 'int')),
    All(lambda env: typeof(('bool',), env, 'bool')),
    All(lambda index: All(lambda env: All(lambda typ:
        Rule(exists(lambda name: conj(lookup(index, env, name), binding(name, typ))),
             typeof(('var', index), env, typ))))),
    All(lambda body: All(lambda env: All(lambda typ:
        Rule(exists(lambda arg: exists(lambda result:
            conj(eq(typ, arrow(arg, result)), forall(lambda name:
                implies(binding(name, arg), typeof(body, cons(name, env), result)))))),
             typeof(('lam', body), env, typ))))),
    All(lambda fun: All(lambda arg: All(lambda env: All(lambda typ:
        Rule(exists(lambda argtype: conj(typeof(fun, env, arrow(argtype, typ)),
                                         typeof(arg, env, argtype))),
             typeof(('app', fun, arg), env, typ)))))),
    All(lambda left: All(lambda right: All(lambda env: All(lambda typ:
        Rule(exists(lambda a: exists(lambda b:
            conj(eq(typ, ('pair', a, b)), typeof(left, env, a), typeof(right, env, b)))),
             typeof(('pair', left, right), env, typ)))))),
    All(lambda value: All(lambda body: All(lambda env: All(lambda typ:
        Rule(forall(lambda name: exists(lambda a:
            rule(typeof(value, env, a),
                 lambda t: (typeof(value, env, t), binding(name, t)),
                 typeof(body, cons(name, env), typ), arity=1))),
             typeof(('let', value, body), env, typ)))))),
]


def infer(expr, count=1):
    return run(count, lambda typ: typeof(expr, (), typ), PROGRAM)


if __name__ == '__main__':
    identity = ('lam', ('var', 0))
    polymorphic = ('let', identity,
                   ('pair', ('app', ('var', 0), ('int',)),
                            ('app', ('var', 0), ('bool',))))
    print(infer(identity))
    print(infer(polymorphic))

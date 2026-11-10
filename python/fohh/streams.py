from __future__ import annotations

from collections.abc import Callable

from .syntax import Stream, Substitution


# Streams: None, (answer, rest), or a zero-argument suspension. Delaying
# recursive proof steps makes disjunction and backchaining interleave fairly.
def mplus(a: Stream, b: Stream) -> Stream:
    if a is None:
        return b
    if callable(a):
        return lambda: mplus(b, a())
    return (a[0], lambda: mplus(b, a[1]))


def bind(stream: Stream, goal: Callable[[Substitution], Stream]) -> Stream:
    if stream is None:
        return None
    if callable(stream):
        return lambda: bind(stream(), goal)
    return mplus(goal(stream[0]), lambda: bind(stream[1], goal))

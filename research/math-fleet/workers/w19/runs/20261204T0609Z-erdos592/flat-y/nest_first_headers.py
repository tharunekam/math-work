"""Directly reconstruct S(0)'s complete marked skeleton from local quotas.

Compare to the independent first-host/split physical gap formulas at arbitrary
depth, including unary levels. This checks a conditional header claim only.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import TypeAlias

F, S, T = 1, 2, 3
Tree: TypeAlias = int | tuple['Tree', ...]


def physical(gaps: tuple[int, ...], marks: tuple[int, ...], level: int) -> Tree:
    assert len(marks) == len(gaps) + 1 and all(1 <= h <= level for h in gaps)
    if level == 0:
        return marks[0]
    starts = [0] + [i + 1 for i, h in enumerate(gaps) if h == level] + [len(marks)]
    return tuple(physical(gaps[i:j-1], marks[i:j], level - 1)
                 for i, j in zip(starts, starts[1:]))


def shape(gaps: tuple[int, ...], level: int) -> Tree:
    return physical(gaps, (T,) * (len(gaps) + 1), level)


def recolor(view: Tree, tag: int) -> Tree:
    return tuple(recolor(x, tag) for x in view) if isinstance(view, tuple) else tag


def local(role: str, h: int, depth: int, n: int, m: int) -> list[tuple[int, str]]:
    """One deliberately causal decision: read only this node's two quotas."""
    assert n > 0 and m > 0
    if role == 'host':
        assert depth >= h
        if depth > h:
            assert m == 1
            return [(T, 'host')] + [(F, '')] * (n - 1)
        assert n >= 2 and m >= 2
        return ([(T, 'initial')] + [(S, '')] * (m - 2) +
                [(T, 'endpoint')] + [(F, '')] * (n - 2))
    if role == 'initial':
        assert n == 1
        return [(T, 'initial')] + [(S, '')] * (m - 1)
    assert role == 'endpoint'
    return [(S, '')] * (m - 1) + [(T, 'endpoint')] + [(F, '')] * (n - 1)


def merge(f: Tree, s: Tree, h: int, depth: int, role: str) -> Tree:
    if not isinstance(f, tuple):
        assert depth == 0 and not isinstance(s, tuple)
        return T
    assert depth > 0 and isinstance(s, tuple)
    tags = local(role, h, depth, len(f), len(s))
    fs, ss = iter(f), iter(s)
    result = []
    for tag, child_role in tags:
        if tag == F:
            result.append(recolor(next(fs), F))
        elif tag == S:
            result.append(recolor(next(ss), S))
        else:
            result.append(merge(next(fs), next(ss), h, depth - 1, child_role))
    assert next(fs, None) is None and next(ss, None) is None
    return tuple(result)


@dataclass(frozen=True)
class Pair:
    x: tuple[int, ...]
    y: tuple[int, ...]


def verify(ab: Pair, ac: Pair, bc: Pair, depth: int) -> dict:
    assert all(len(p.x) == len(p.y) + 1 for p in (ab, ac, bc))
    h = ab.x[0]
    assert h == max(ac.x)
    # The marker positions here come directly from the independently proved
    # cuts/indices of the physical schedule, not from the header table.
    ag = ac.x + ab.x[1:]
    at = (T,) + (S,) * (len(ac.x) - 1) + (T,) + (F,) * len(ab.y)
    bg = bc.x + ab.y
    bt = (S,) * len(bc.x) + (T,) + (F,) * len(ab.y)
    cg = bc.y + ac.y
    ct = (S,) * len(bc.y) + (T,) + (F,) * len(ac.y)
    for f, s, role, gaps, marks in [(ab.x, ac.x, 'host', ag, at),
                                     (ab.y, bc.x, 'endpoint', bg, bt),
                                     (ac.y, bc.y, 'endpoint', cg, ct)]:
        assert merge(shape(f, depth), shape(s, depth), h, depth, role) == physical(gaps, marks, depth)
    return {'depth': depth, 'host_height': h,
            'pair_x_lengths': [len(p.x) for p in (ab, ac, bc)],
            'three_physical_trees_equal': True}


if __name__ == '__main__':
    import json
    cases = [
      (Pair((1,), ()), Pair((1,), ()), Pair((1,), ()), 1),
      (Pair((1,3,2,1), (2,1,3)), Pair((1,1,1), (3,1)), Pair((2,1), (3,)), 3),
      (Pair((2,1,3,2,1), (3,1,1,2)), Pair((1,2,2,1), (1,3,2)), Pair((3,), ()), 3),
      (Pair((3,1,1,2), (2,3,1)), Pair((2,1,3,2,3,1), (3,2,1,3,1)),
       Pair((1,3,2), (2,1)), 3),
      (Pair((3,2,1,4,2), (1,3,2,4)), Pair((1,2,3,2), (2,4,1)),
       Pair((2,4,3), (4,1)), 5),
    ]
    print(json.dumps({'scope': 'local reader tags versus physical S(0) trees',
                      'cases': [verify(*case) for case in cases]}, indent=2))

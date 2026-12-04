"""Finish-aware five-phase formula with two chosen B host gaps.

No target schedule search. Exact sufficient conditions are checked at entry.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'frontier'))
from height_schedule import verify


def conditions(x, h, a, q, s, p, t):
    m = len(x)
    return (0 < h and 1 <= a < q < s < m and 0 <= p < t < m
            and max(x[:a]) == x[0]
            and max(x[1:q]) == x[a]
            and max(x[a+1:s]) == x[q]
            and max(x[q+1:]) == x[s]
            and h <= x[p] and x[t] == h and max(x[p+1:]) <= h)


def five_phase_general(x, h, a, q, s, p, t):
    x = tuple(x)
    m = len(x)
    assert conditions(x, h, a, q, s, p, t)
    w = [(0, 3, 0)]
    for j in range(p + 1):
        w.append((1, 2, 0 if j == 0 else x[j-1]))
        w.append((2, 3 if j == p else 2, 0 if j == 0 else h))
    w.append((1, 1, x[p]))
    # H1: AB prefix inside AC gap zero; close B's first BC host p.
    for i in range(1, a + 1):
        w.append((0, 3 if i == a else 1, x[i-1]))
        w.append((1, 3 if i == a else 1, h))
    # V2: AC prefix inside AB gap a.
    for j in range(1, q):
        w.append((2, 1, h))
        w.append((0, 3 if j == q-1 else 2, x[j]))
    # Both A games now await the other owner. Advance the BC middle while
    # leaving those two pending marks open, then return AC and AB in order.
    for j in range(p + 1, t):
        w.append((2, 2, h))
        w.append((1, 2, x[j]))
    w.append((2, 3, h))
    w.append((1, 1, h))
    # H3: AB middle inside AC gap q; close B's second host t of height h.
    for i in range(a + 1, s):
        w.append((0, 3 if i == s-1 else 1, x[i]))
        w.append((1, 3 if i == s-1 else 1, h))
    # V4: AC suffix inside AB gap s.
    for j in range(q + 1, m):
        w.append((2, 1, h))
        w.append((0, 3 if j == m-1 else 2, x[j]))
    # AC is terminal. BC suffix stays inside one pending AB interval h.
    for j in range(t + 1, m):
        w.append((2, 2, h))
        w.append((1, 2, x[j]))
    # C now finishes; the AB tail is permitted.
    for j in range(s + 1, m):
        w.append((1, 1, h))
        w.append((0, 1, x[j]))
    result = tuple(w)
    verify(x, (h,)*(m-1), max((h,)+x), result)
    return result


def hard_three_level_schedule(x, h):
    x = tuple(x)
    assert h in (1, 2) and x[0] == x[-1] == 1 and max(x) == 3
    q = x.index(3)
    last_three = max(i for i, v in enumerate(x) if v == 3)
    assert 2 in x[:q] and 2 in x[last_three+1:]
    a = x.index(2)
    suffix_max = max(x[q+1:])
    s = max(i for i in range(q+1, len(x)) if x[i] == suffix_max)
    if h == 1:
        p, t = len(x)-2, len(x)-1
    else:
        p = last_three
        t = max(i for i, v in enumerate(x) if v == 2)
    return five_phase_general(x, h, a, q, s, p, t)


if __name__ == '__main__':
    import json
    words = [
        (1,2,3,2,1),
        (1,2,3,1,3,2,1),
        (1,2,1,2,3,2,1,2,1),
        (1,)*30 + (2,1)*20 + (3,1,2,3)*15 + (2,1)*25 + (1,)*40,
    ]
    result = []
    for x in words:
        for h in (1,2):
            schedule = hard_three_level_schedule(x, h)
            result.append({'x_gaps':len(x),'h':h,'events':len(schedule)})
    print(json.dumps({'formula_examples':result,'target_search_used':False}))

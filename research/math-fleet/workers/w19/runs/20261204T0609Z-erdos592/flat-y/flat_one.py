"""A direct five-phase construction for all uniform height-three X, Y=1.

The proof is in FLAT_ONE.md. This constructs a word and independently checks
it; it never searches for a target schedule.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'frontier'))
from nesting_templates import s_conditions, s_schedule, u_conditions, u_schedule
from height_schedule import verify


def five_phase_schedule(x, a, q, s):
    """A's two profiles take horizontal/vertical/horizontal/vertical/tail phases."""
    x = tuple(x)
    m = len(x)
    assert 1 <= a < q < s < m
    assert x[0] == x[-1] == 1
    assert max(x[:a]) == x[0]
    assert max(x[1:q]) == x[a]
    assert max(x[a+1:s]) == x[q]
    assert max(x[q+1:]) == x[s]
    w = [(0, 3, 0)]
    # All but B's last two BC gaps precede its AB span. The penultimate
    # gap is seeded before B's first AB mark, and its last gap is exactly 1.
    for j in range(m - 1):
        w.append((1, 2, 0 if j == 0 else x[j-1]))
        w.append((2, 3 if j == m-2 else 2, 0 if j == 0 else 1))
    w.append((1, 1, x[m-2]))
    # H1: AB prefix inside AC's first gap.
    for i in range(1, a + 1):
        w.append((0, 3 if i == a else 1, x[i-1]))
        w.append((1, 3 if i == a else 1, 1))
    # V2: AC prefix inside AB's gap a.
    for j in range(1, q):
        w.append((2, 1, 1))
        w.append((0, 3 if j == q-1 else 2, x[j]))
    w.append((2, 3, 1))
    w.append((1, 1, 1))
    # H3: AB middle inside AC's gap q.
    for i in range(a + 1, s):
        w.append((0, 3 if i == s-1 else 1, x[i]))
        w.append((1, 3 if i == s-1 else 1, 1))
    # BC is now terminal. V4: AC suffix inside AB's gap s.
    for j in range(q + 1, m):
        w.append((2, 1, 1))
        w.append((0, 3 if j == m-1 else 2, x[j]))
    # C finishes, releasing the remaining AB suffix.
    for j in range(s + 1, m):
        w.append((1, 1, 1))
        w.append((0, 1, x[j]))
    return tuple(w)


def flat_one_schedule(x):
    x = tuple(x)
    assert x and all(1 <= t <= 3 for t in x)
    m = len(x)
    y = (1,) * (m - 1)
    p = max(i for i, v in enumerate(x) if v == max(x))
    if u_conditions(x, y, p):
        result = u_schedule(x, y, p)
        branch = 'U(last maximum)'
    else:
        q = x.index(max(x))
        if s_conditions(x, y, q):
            result = s_schedule(x, y, q)
            branch = 'S(first maximum)'
        else:
            # Failure of S/U with heights at most 3 gives precisely these
            # endpoint/intermediate-height facts.
            assert max(x) == 3 and x[0] == x[-1] == 1
            a = x.index(2)
            assert 1 <= a < q
            suffix_max = max(x[q+1:])
            s = max(i for i in range(q+1, m) if x[i] == suffix_max)
            result = five_phase_schedule(x, a, q, s)
            branch = 'five phases'
    verify(x, y, 3, result)
    return result, branch


if __name__ == '__main__':
    import json
    examples = [
        (1,),
        (1, 2, 1, 2, 1),
        (2, 3, 3, 2, 1),
        (1, 2, 3, 2, 2),
        (1, 1, 3, 2, 1),
        (1, 2, 3, 2, 1),
        (1, 2, 3, 1, 3, 2, 1),
        (1, 2, 1, 2, 3, 2, 1, 2, 1),
        (1,)*30 + (2,1)*20 + (3,1,2,3)*15 + (2,1)*25 + (1,)*40,
    ]
    checks = []
    for x in examples:
        schedule, branch = flat_one_schedule(x)
        checks.append({'x_gaps': len(x), 'branch': branch, 'events': len(schedule)})
    print(json.dumps({'formula_examples': checks, 'target_search_used': False}))

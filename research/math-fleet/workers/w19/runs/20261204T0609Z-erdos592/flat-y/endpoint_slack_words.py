"""Independent pair lengths, arbitrary nonflat second profiles, explicit middle host.

Both host heights can exceed the maxima they absorb. No schedule search.
The last-host case is proper: no early C finish is needed.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'frontier'))
from gluing import verify_profiles


def middle(profiles, q):
    (x, y), (u, v), (z, t) = profiles
    p, s, r = len(y), len(v), len(t)
    assert all(len(xx) == len(yy) + 1 for xx, yy in profiles)
    assert 0 <= q <= p and x[q] >= max(u)
    assert q == p or y[q] >= max(z)
    w = []
    # AB prefix. Its qth A cut does not open AC.
    for i in range(q + 1):
        w.append((0, 1, 0 if i == 0 else x[i-1]))
        w.append((1, 3 if i == q else 1, 0 if i == 0 else y[i-1]))
    # Separate A leaf seeds the entire AB host; finish AC at the shared AB leaf.
    w.append((0, 2, x[q]))
    for j in range(s + 1):
        w.append((2, 3 if j == s else 1, 0 if j == 0 else v[j-1]))
        w.append((0, 3 if j == s else 2, u[j]))
    # BC-right's initial leaf was the last AC-right leaf.
    for j in range(r + 1):
        w.append((1, 2, z[j]))
        if j < r:
            w.append((2, 2, t[j]))
    # AB can finish after C's two incident clocks expire. Its next B leaf,
    # when present, supplies the larger host height y[q].
    for j in range(q + 1, p + 1):
        w.append((1, 1, y[j-1]))
        w.append((0, 1, x[j]))
    return tuple(w)


def check():
    cases = [
        ((([1], []), ([1], []), ([1], [])), 0, 1),
        ((([1, 3], [2]), ([2, 1, 2], [3, 1]), ([3], [])), 1, 3),
        ((([2, 1, 4], [4, 3]), ([1, 3, 2, 3], [1, 4, 2]),
          ([3, 2, 4], [2, 1])), 2, 4),
        ((([3, 1, 2], [3, 1]), ([2, 1, 2], [1, 3]),
          ([1, 2, 2, 1], [2, 1, 3])), 0, 3),
        ((([1, 4, 2, 1], [1, 3, 1]), ([1, 2, 3], [4, 2]),
          ([1, 2], [3])), 1, 4),
    ]
    out = []
    for pp, q, k in cases:
        w = middle(pp, q)
        assert verify_profiles(pp, k, w)
        out.append(dict(q=q, K=k, x_lengths=[len(x) for x, y in pp],
                        first_host=pp[0][0][q], inner_A_max=max(pp[1][0]),
                        second_host=None if q == len(pp[0][1]) else pp[0][1][q],
                        inner_B_max=max(pp[2][0]), events=len(w)))
    return out


if __name__ == '__main__':
    import json
    print(json.dumps({'constructor': 'two distinct endpoint gaps for an arbitrary middle host',
                      'cases': check()}, indent=2))

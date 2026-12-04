"""Compare the explicitly causal middle-host headers with independent S(0)/U-style gaps."""
import json
from nest_first_headers import F, S, T, physical, shape, recolor
from endpoint_slack_words import middle
from gluing import verify_profiles


def allocate(f, s, depth, target, role):
    if isinstance(f, int):
        assert depth == 0 and isinstance(s, int)
        return T
    n, m = len(f), len(s)
    if role == 'SF':
        tags = [(S, '')]*(m-1) + [(T, role)] + [(F, '')]*(n-1)
    elif role == 'FS':
        tags = [(F, '')]*(n-1) + [(T, role)] + [(S, '')]*(m-1)
    elif role == 'final':
        tags = [(F, '')]*(n-1) + [(S, '')]*(m-1) + [(T, role)]
    elif depth > target:
        assert m == 1
        tags = [(T, role)] + [(F, '')]*(n-1)
    else:
        assert depth == target and n >= 2
        if role == 'middle-A':
            tags = [(F, '')] + [(S, '')]*(m-1) + [(T, 'SF')] + [(F, '')]*(n-2)
        else:
            assert role == 'middle-B'
            tags = [(T, 'FS')] + [(S, '')]*(m-1) + [(F, '')]*(n-1)
    fi, si, children = iter(f), iter(s), []
    for mask, child_role in tags:
        if mask == F:
            children.append(recolor(next(fi), F))
        elif mask == S:
            children.append(recolor(next(si), S))
        else:
            children.append(allocate(next(fi), next(si), depth-1, target, child_role))
    assert next(fi, None) is None and next(si, None) is None
    return tuple(children)


def verify(profiles, q, depth):
    (x, y), (u, v), (z, t) = profiles
    p = len(y)
    assert all(len(a) == len(b)+1 for a,b in profiles)
    assert x[q] >= max(u)
    if q < p:
        assert y[q] >= max(z)
        assert all(h < x[q] for h in x[:q]) and all(h < y[q] for h in y[:q])
    w = middle(profiles, q)
    assert verify_profiles(profiles, depth, w)
    specs = ((x, u, x[q], 'final' if p == q else 'middle-A'),
             (y, z, 0 if q == p else y[q], 'FS' if q == p else 'middle-B'),
             (v, t, 0, 'FS'))
    for o, (f, s, target, role) in enumerate(specs):
        events = [(mask,gap) for owner,mask,gap in w if owner == o]
        assert events[0][1] == 0
        actual = physical(tuple(gap for _,gap in events[1:]), tuple(mask for mask,_ in events), depth)
        planned = allocate(shape(f, depth), shape(s, depth), depth, target, role)
        assert actual == planned
    return dict(q=q, proper_endpoint=q==p, X=x, Y=y, max_AC=max(u), max_BC=max(z))


if __name__ == '__main__':
    fixtures = [
        ((((1,), ()), ((1,), ()), ((1,), ())), 0, 1),
        ((((3,1,4), (2,4)), ((2,1,3), (1,4)), ((3,1), (3,))), 2, 4),
        ((((3,4,2,4), (2,4,1)), ((2,1,2), (4,2)), ((1,2,1), (4,3))), 0, 4),
        ((((1,3,4,1), (1,2,4)), ((2,1), (3,)), ((2,1,2), (2,3))), 1, 4),
        ((((1,2,4,3,2), (1,1,3,4)), ((2,3,1,4), (1,4,2)), ((1,3), (3,))), 2, 5),
    ]
    print(json.dumps({'scope':'local quotas and previously fixed target heights, no q lookup by allocator',
                      'checks':[verify(*fixture) for fixture in fixtures]}, indent=2))

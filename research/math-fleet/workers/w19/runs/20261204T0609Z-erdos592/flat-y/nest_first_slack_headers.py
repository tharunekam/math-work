"""One unconditionally chosen local A plan; no H parameter or nonlocal selector."""
import json
from nest_first_headers import Pair, F, S, T, physical, shape, recolor


def merge_start(f, s):
    if isinstance(f, int):
        assert isinstance(s, int)
        return T
    # The only branch in a shared non-leaf is its shape: its first children
    # are shared, all remaining S children precede all remaining F children.
    return ((merge_start(f[0], s[0]),) +
            tuple(recolor(child, S) for child in s[1:]) +
            tuple(recolor(child, F) for child in f[1:]))


def verify(xab, xac, k):
    h = xab[0]
    assert max(xac) <= h
    physical_gaps = xac + xab
    physical_marks = (T,) + (S,) * len(xac) + (F,) * len(xab)
    expected = physical(physical_gaps, physical_marks, k)
    actual = merge_start(shape(xab, k), shape(xac, k))
    assert actual == expected
    return {'K': k, 'first_AB': h, 'max_AC': max(xac),
            'AB_X': xab, 'AC_X': xac, 'local_tree_matches': True}


if __name__ == '__main__':
    fixtures = [
        ((1,), (1,), 1),
        ((2,), (1,), 3),
        ((3,1,2,3), (2,2,1,2,1), 3),
        ((3,1,2,3), (3,2,1,3,1), 3),
        ((4,3,5,2), (1,3,1,2), 5),
    ]
    print(json.dumps({'scope': 'unconditional reader algorithm; conditional exact shape',
                      'cases': [verify(*case) for case in fixtures]}, indent=2))

"""Direct finish-prefix dual of the two-host nesting construction.

No time-reversal symmetry is assumed. The owner events are written explicitly.
"""
from random import Random
from gluing import verify_profiles


def maximum(values):
    return max(values, default=0)


def conditions(x, yab, yac, ybc, q, p):
    m = len(x)
    return (m >= 2 and all(len(y) == m - 1 for y in (yab, yac, ybc))
            and 1 <= q < m and 1 <= p < m
            and maximum(x[q+1:]) <= x[-1]
            and maximum(x[:-1]) <= x[q]
            and maximum(x[:p]) <= yab[q-1]
            and maximum(yab[q:]) <= x[p]
            and maximum(yac) <= ybc[p-1])


def schedule(x, yab, yac, ybc, q, p):
    x, yab, yac, ybc = map(tuple, (x, yab, yac, ybc))
    assert conditions(x, yab, yac, ybc, q, p)
    m = len(x)
    w = []
    # AB runs to its q-th A cut, which also starts AC.
    for i in range(q):
        w.append((0, 1, 0 if i == 0 else x[i-1]))
        w.append((1, 1, 0 if i == 0 else yab[i-1]))
    w.append((0, 3, x[q-1]))
    # The pending AB-Y gap q-1 contains the BC-X prefix.
    w.append((1, 2, yab[q-1]))
    for j in range(p):
        w.append((2, 2, 0 if j == 0 else ybc[j-1]))
        w.append((1, 3 if j == p-1 else 2, x[j]))
    # C's pending BC-Y gap p-1 contains the whole AC-Y copy.
    w.append((2, 1, ybc[p-1]))
    if q == m - 1:
        # The final AB-X gap contains all of AC.
        for j in range(1, m + 1):
            w.append((0, 3 if j == m else 2, x[j-1]))
            if j < m:
                w.append((2, 3 if j == m-1 else 1, yac[j-1]))
    else:
        # AB-X gap q contains AC through its penultimate A cut.
        for j in range(1, m):
            w.append((0, 3 if j == m-1 else 2, x[j-1]))
            w.append((2, 3 if j == m-1 else 1, yac[j-1]))
        # AC's last X gap contains the remaining AB-X suffix.
        for i in range(q + 1, m):
            w.append((1, 1, yab[i-1]))
            w.append((0, 3 if i == m-1 else 1, x[i]))
    # AB and AC have exhausted their cuts. The first new B event closes
    # the BC-X host gap p that contains the AB-Y suffix.
    for j in range(p + 1, m + 1):
        w.append((1, 2, x[j-1]))
        if j < m:
            w.append((2, 2, ybc[j-1]))
    return tuple(w)


def self_check():
    fixtures = [
        ((1, 3, 1), (2, 2), (1, 2), (2, 1), 1, 1),
        ((1, 2, 3, 2), (2, 2, 2), (1, 1, 2), (1, 2, 1), 2, 2),
        ((1, 2, 3), (3, 2), (2, 3), (1, 3), 2, 2)]
    for x, yab, yac, ybc, q, p in fixtures:
        w = schedule(x, yab, yac, ybc, q, p)
        verify_profiles(((x, yab), (x, yac), (x, ybc)), 3, w)
    rng = Random(5921903)
    checked, attempted = 0, 0
    while checked < 100 and attempted < 30000:
        attempted += 1
        m = rng.randint(2, 15)
        x = tuple(rng.randint(1, 3) for _ in range(m))
        yab, yac, ybc = [tuple(rng.randint(1, 3) for _ in range(m-1)) for _ in range(3)]
        q, p = rng.randrange(1, m), rng.randrange(1, m)
        if conditions(x, yab, yac, ybc, q, p):
            w = schedule(x, yab, yac, ybc, q, p)
            verify_profiles(((x, yab), (x, yac), (x, ybc)), 3, w)
            checked += 1
    assert checked == 100
    return {'hand_fixtures_verified':len(fixtures),
            'further_direct_certificates_verified':checked,
            'condition_samples':attempted,'target_schedule_search_used':False}


if __name__ == '__main__':
    import json
    print(json.dumps(self_check()))

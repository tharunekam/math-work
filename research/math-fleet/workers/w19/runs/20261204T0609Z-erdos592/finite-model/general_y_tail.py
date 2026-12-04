"""A finish-aware two-host nesting construction with arbitrary Y profiles.

This extends the flat-Y finish-tail construction by retaining the extra
C-span height condition; it does not assume the three Y profiles agree.
"""
from random import Random
from gluing import verify_profiles


def maximum(values):
    return max(values, default=0)


def conditions(x, yab, yac, ybc, q, p):
    m = len(x)
    return (m >= 2 and all(len(y) == m - 1 for y in (yab, yac, ybc))
            and 0 <= q < m - 1 and 0 <= p < m - 1
            and maximum(x[:q]) <= x[0]
            and maximum(x[1:]) <= x[q]
            and maximum(yab[:q]) <= x[p]
            and maximum(x[p+1:]) <= yab[q]
            and maximum(yac) <= ybc[p])


def schedule(x, yab, yac, ybc, q, p):
    x, yab, yac, ybc = map(tuple, (x, yab, yac, ybc))
    assert conditions(x, yab, yac, ybc, q, p)
    c = len(x) + 1
    w = [(0, 3, 0)]
    # C's BC cut p is also its first AC cut.
    for j in range(p + 1):
        w.append((1, 2, 0 if j == 0 else x[j - 1]))
        w.append((2, 3 if j == p else 2, 0 if j == 0 else ybc[j - 1]))
    w.append((1, 3 if q == 0 else 1, x[p]))
    # B's X gap p contains the initial AB-Y segment.
    for i in range(1, q + 1):
        w.append((0, 3 if i == q else 1, x[i - 1]))
        w.append((1, 3 if i == q else 1, yab[i - 1]))
    # A's X gap q contains the remaining AC-X segment.
    if q == 0:
        for j in range(1, c):
            w.append((0, 3 if j == c - 1 else 2, x[j - 1]))
            if j < c - 1:
                w.append((2, 1, yac[j - 1]))
    else:
        for j in range(1, c - 1):
            w.append((2, 1, yac[j - 1]))
            w.append((0, 3 if j == c - 2 else 2, x[j]))
    # AC is exhausted. Close the BC-Y gap that contains the full AC-Y span.
    w.append((2, 2, ybc[p]))
    # Finish BC inside B's still-pending AB-Y gap q.
    for j in range(p + 2, c):
        w.append((1, 2, x[j - 1]))
        if j < c - 1:
            w.append((2, 2, ybc[j - 1]))
    # C can finish. B closes its host Y gap, then AB finishes.
    for j in range(q + 1, c - 1):
        w.append((1, 1, yab[j - 1]))
        w.append((0, 1, x[j]))
    return tuple(w)


def self_check():
    fixtures = [
        ((1, 3, 1), (2, 2), (1, 2), (1, 2), 1, 1),
        ((2, 1, 3, 2, 1), (1, 2, 2, 1), (3, 1, 1, 1), (1, 1, 1, 3), 2, 3),
        ((2, 1, 2, 1, 3, 1, 1), (1, 2, 1, 1, 1, 2),
         (2, 3, 1, 2, 1, 1), (1, 1, 2, 1, 3, 1), 4, 4)]
    for x, yab, yac, ybc, q, p in fixtures:
        w = schedule(x, yab, yac, ybc, q, p)
        verify_profiles(((x, yab), (x, yac), (x, ybc)), 3, w)
    rng = Random(5921902)
    checked, attempted = 0, 0
    while checked < 100 and attempted < 20000:
        attempted += 1
        m = rng.randint(2, 15)
        x = tuple(rng.randint(1, 3) for _ in range(m))
        yab, yac, ybc = [tuple(rng.randint(1, 3) for _ in range(m-1)) for _ in range(3)]
        q, p = rng.randrange(m-1), rng.randrange(m-1)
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

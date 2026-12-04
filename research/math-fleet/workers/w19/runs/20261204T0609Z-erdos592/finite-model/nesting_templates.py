"""Explicit all-length S(q) and U(p) nesting schedules.

These reconstruct the static families mentioned in prior research notes.
No claim of originality or completeness for height three is made.
"""
from itertools import product
from gluing import verify_profiles


def maximum(values):
    return max(values, default=0)


def s_conditions(x, y, q):
    return (0 <= q < len(x) and maximum(x[:q]) <= x[0]
            and maximum(x[1:]) <= x[q] and maximum(y[:q]) <= x[-1])


def u_conditions(x, y, p):
    return (0 <= p < len(x) and maximum(x[p+1:]) <= x[-1]
            and maximum(x[:-1]) <= x[p] and maximum(y[p:]) <= x[0])


def middle_conditions(x, y, q, dual=False):
    j = q - 1 if dual else q
    return 0 <= q < len(x) and 0 <= j < len(y) and maximum(x) <= x[q] <= y[j]


def s_schedule(x, y, q):
    x, y = tuple(x), tuple(y)
    assert len(x) == len(y) + 1 and x and s_conditions(x, y, q)
    c = len(x) + 1
    w = [(0, 3, 0)]
    # BC almost completes; C's last BC mark is its first AC mark.
    for j in range(c - 1):
        w.append((1, 2, 0 if j == 0 else x[j - 1]))
        w.append((2, 3 if j == c - 2 else 2, 0 if j == 0 else y[j - 1]))
    w.append((1, 3 if q == 0 else 1, x[-1]))
    # Build the AB prefix inside the first AC gap.
    for i in range(1, q + 1):
        w.append((0, 3 if i == q else 1, x[i - 1]))
        w.append((1, 3 if i == q else 1, y[i - 1]))
    # BC is now exhausted; complete AC inside AB's host gap q.
    if q == 0:
        for j in range(1, c):
            w.append((0, 3 if j == c - 1 else 2, x[j - 1]))
            if j < c - 1:
                w.append((2, 1, y[j - 1]))
    else:
        for j in range(1, c - 1):
            w.append((2, 1, y[j - 1]))
            w.append((0, 3 if j == c - 2 else 2, x[j]))
    # C finishes, releasing both remaining owners to finish AB.
    for j in range(q + 1, c - 1):
        w.append((1, 1, y[j - 1]))
        w.append((0, 1, x[j]))
    return tuple(w)


def u_schedule(x, y, p):
    x, y = tuple(x), tuple(y)
    assert len(x) == len(y) + 1 and x and u_conditions(x, y, p)
    c = len(x) + 1
    w = []
    # The first BC cut occurs at AB's p-th B cut.
    for i in range(p):
        w.append((0, 1, 0 if i == 0 else x[i - 1]))
        w.append((1, 1, 0 if i == 0 else y[i - 1]))
    w.append((0, 3, 0 if p == 0 else x[p - 1]))
    w.append((1, 3, 0 if p == 0 else y[p - 1]))
    if p == c - 2:
        # The final AB gap hosts the whole AC copy.
        for j in range(c - 1):
            w.append((2, 3 if j == c - 2 else 1, 0 if j == 0 else y[j - 1]))
            w.append((0, 3 if j == c - 2 else 2, x[j]))
    else:
        w.append((2, 1, 0))
        # AB gap p hosts all but the final AC gap.
        for j in range(1, c - 1):
            w.append((0, 3 if j == c - 2 else 2, x[j - 1]))
            w.append((2, 3 if j == c - 2 else 1, y[j - 1]))
        # The final AC gap hosts the remaining AB suffix.
        for i in range(p + 1, c - 1):
            w.append((1, 1, y[i - 1]))
            w.append((0, 3 if i == c - 2 else 1, x[i]))
    # C's first BC mark was its last AC mark; finish BC now.
    for i in range(1, c):
        w.append((1, 2, x[i - 1]))
        if i < c - 1:
            w.append((2, 2, y[i - 1]))
    return tuple(w)


def middle_schedule(x, y, q, dual=False):
    x, y = tuple(x), tuple(y)
    assert len(x) == len(y) + 1 and middle_conditions(x, y, q, dual)
    c = len(x) + 1
    w = []
    for i in range(q):
        w.append((0, 1, 0 if i == 0 else x[i - 1]))
        w.append((1, 1, 0 if i == 0 else y[i - 1]))
    w.append((0, 3, 0 if q == 0 else x[q - 1]))
    if not dual:
        w.append((1, 3, 0 if q == 0 else y[q - 1]))
        # X[q] absorbs the full AC copy. C glues its two Y copies.
        for j in range(c - 1):
            w.append((2, 3 if j == c - 2 else 1, 0 if j == 0 else y[j - 1]))
            w.append((0, 3 if j == c - 2 else 2, x[j]))
        # Y[q] absorbs the full BC copy and its closing AB leaf.
        for i in range(1, c):
            w.append((1, 2, x[i - 1]))
            if i < c - 1:
                w.append((2, 2, y[i - 1]))
    else:
        # Y[q-1] absorbs BC, beginning with an extra height-Y[q-1] gap.
        w.append((1, 2, y[q - 1]))
        for j in range(c - 1):
            w.append((2, 3 if j == c - 2 else 2, 0 if j == 0 else y[j - 1]))
            w.append((1, 3 if j == c - 2 else 2, x[j]))
        # BC is exhausted; X[q] absorbs AC and C then finishes.
        for j in range(1, c):
            w.append((0, 3 if j == c - 1 else 2, x[j - 1]))
            if j < c - 1:
                w.append((2, 1, y[j - 1]))
    for j in range(q + 1, c - 1):
        w.append((1, 1, y[j - 1]))
        w.append((0, 1, x[j]))
    return tuple(w)


def self_check():
    results = []
    for c in (2, 3, 4):
        covered, certificates = 0, 0
        middle_added, middle_certificates = 0, 0
        for word in product((1, 2, 3), repeat=2*c-3):
            x, y = word[:c-1], word[c-1:]
            found = False
            for q in range(c-1):
                if s_conditions(x, y, q):
                    verify_profiles(((x, y),)*3, 3, s_schedule(x, y, q))
                    certificates += 1
                    found = True
                if u_conditions(x, y, q):
                    verify_profiles(((x, y),)*3, 3, u_schedule(x, y, q))
                    certificates += 1
                    found = True
            covered += found
            has_middle = False
            for q, dual in product(range(c-1), (False, True)):
                if middle_conditions(x, y, q, dual):
                    verify_profiles(((x, y),)*3, 3, middle_schedule(x, y, q, dual))
                    middle_certificates += 1
                    has_middle = True
            middle_added += has_middle and not found
        results.append({'cuts':c,'profiles':3**(2*c-3),
                        'S_U_covered':covered,'S_U_certificates_verified':certificates,
                        'middle_additional_coverage':middle_added,
                        'middle_certificates_verified':middle_certificates})
    return {'formula_checks':results,'schedule_search_used':False}


if __name__ == '__main__':
    import json
    print(json.dumps(self_check()))

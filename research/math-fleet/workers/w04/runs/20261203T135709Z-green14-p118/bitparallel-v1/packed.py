"""Native diagnostic. Point q, lane j is bit (width*q+j) of a nonnegative integer."""
from collections import Counter

N = 218
TRIPLES = tuple((a, a+d, a+2*d) for d in range(1, 109) for a in range(N-2*d))
RUNS = tuple(tuple(a+i*d for i in range(15)) for d in range(1, 16) for a in range(N-14*d))


def assignment_planes(red, possible, choices):
    assert len(set(choices)) == len(choices)
    assert set(choices) <= set(possible) - set(red)
    n = 1 << len(choices)
    full = (1 << n) - 1
    reds = [full if p in red else 0 for p in range(N)]
    blues = [0 if p in possible else full for p in range(N)]
    for j, p in enumerate(choices):
        mask = (1 << (1 << j)) - 1
        mask <<= 1 << j
        size = 2 << j
        while size < n:
            mask |= mask << size
            size *= 2
        reds[p], blues[p] = mask, full ^ mask
    return n, reds, blues


def order_choices(red, possible, first, k):
    red, possible = set(red), set(possible)
    weights = Counter()
    for row in RUNS:
        if red.isdisjoint(row):
            left = [p for p in row if p in possible]
            for p in left:
                weights[p] += 1 << (15-len(left))
    extras = [p for p, _ in weights.most_common() if p not in first]
    return (list(first) + extras)[:k]


def pack(planes, width):
    return sum(value << (width*p) for p, value in enumerate(planes))


def unpack(value, width):
    mask = (1 << width) - 1
    return [(value >> (width*p)) & mask for p in range(N)]


def broadcast(lanes, width):
    # Repeated shift/OR. No integer multiplication or machine-width assumption.
    blocks, span = lanes, 1
    while span < N:
        blocks |= blocks << (span*width)
        span *= 2
    return blocks & ((1 << (N*width))-1)


def fold_lanes(value, width):
    span = 128
    while span:
        keep = (1 << (span*width)) - 1
        value = (value & keep) | (value >> (span*width))
        span //= 2
    return value


def blue_window(blue, full_board, shift):
    # Concatenation of two windows yields "all blue" and "at most one missing".
    # Window lengths 1+2+4+8=15. The low anchor of the right window is offset.
    every, almost = blue, full_board
    full = {1: (every, almost)}
    for length in (1, 2, 4):
        right, right_almost = every >> (length*shift), almost >> (length*shift)
        every, almost = every & right, (almost & right) | (every & right_almost)
        full[2*length] = every, almost
    every, almost = full[8]
    length = 8
    for extra in (4, 2, 1):
        right, right_almost = full[extra]
        right, right_almost = right >> (length*shift), right_almost >> (length*shift)
        every, almost = every & right, (almost & right) | (every & right_almost)
        length += extra
    return every, almost


def expand15(anchors, shift):
    # Positions 0..7 and 7..14 cover exactly 0..14.
    result = anchors
    for i in (1, 2, 4, 7):
        result |= result << (i*shift)
    return result


def propagate(width, red, blue, alive=None):
    full = (1 << width)-1
    alive = full if alive is None else alive
    board = (1 << (N*width))-1
    red, blue = red & board, blue & board
    alive &= ~fold_lanes(red & blue, width)
    rounds = 0
    while alive:
        rounds += 1
        old_red, old_blue, old_alive = red, blue, alive
        new_blue = 0
        for d in range(1, 109):
            shift = d*width
            b = red >> shift
            c = b >> shift
            valid = (1 << ((N-2*d)*width)) - 1
            new_blue |= (b & c & valid) | ((red & c & valid) << shift) | ((red & b & valid) << (2*shift))
        blue |= new_blue
        bad = red & blue
        new_red = 0
        for d in range(1, 16):
            shift = d*width
            valid = (1 << ((N-14*d)*width))-1
            every, almost = blue_window(blue, board, shift)
            bad |= every & valid
            new_red |= expand15(almost & valid, shift) & ~blue
        red |= new_red
        alive &= ~fold_lanes(bad | (red & blue), width)
        if alive == 0:
            red, blue = 0, 0
            break
        live_board = broadcast(alive, width)
        red, blue = red & live_board, blue & live_board
        if (red, blue, alive) == (old_red, old_blue, old_alive):
            break
    return alive, red, blue, rounds


def row_reference(width, reds, blues):
    # Independent point-array implementation scans the 11,772 triples and 1,590 rows.
    reds, blues = list(reds), list(blues)
    alive = (1 << width)-1
    rounds = 0
    while alive:
        rounds += 1
        r0, b0, a0 = reds.copy(), blues.copy(), alive
        for a, b, c in TRIPLES:
            x, y, z = reds[a], reds[b], reds[c]
            blues[a] |= y & z
            blues[b] |= x & z
            blues[c] |= x & y
        for q in range(N):
            alive &= ~(reds[q] & blues[q])
        for row in RUNS:
            prefix = [alive]
            for q in row:
                prefix.append(prefix[-1] & blues[q])
            alive &= ~prefix[-1]
            suffix = alive
            for j in reversed(range(15)):
                q = row[j]
                reds[q] |= (prefix[j] & suffix) & ~blues[q]
                suffix &= blues[q]
        for q in range(N):
            alive &= ~(reds[q] & blues[q])
        reds = [v & alive for v in reds]
        blues = [v & alive for v in blues]
        if (reds, blues, alive) == (r0, b0, a0):
            break
    return alive, reds, blues, rounds


def scalar_reference(red, blue):
    red, blue = set(red), set(blue)
    while True:
        old = len(red) + len(blue)
        for a, b, c in TRIPLES:
            if a in red and b in red: blue.add(c)
            if a in red and c in red: blue.add(b)
            if b in red and c in red: blue.add(a)
        if not red.isdisjoint(blue):
            return None
        for row in RUNS:
            if not red.isdisjoint(row):
                continue
            free = [q for q in row if q not in blue]
            if not free:
                return None
            if len(free) == 1:
                red.add(free[0])
        if old == len(red) + len(blue):
            return red, blue

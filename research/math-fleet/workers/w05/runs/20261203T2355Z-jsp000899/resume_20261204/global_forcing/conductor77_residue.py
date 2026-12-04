"""Exact maximum size of a non-diagonal normalized clique for conductor 7*11^a."""
from collections import Counter
from itertools import permutations

P = 11
Q = P**3
DIGITS = [tuple((a // P**j) % P for j in range(3)) for a in range(Q)]


def sub(a, b):
    x, y, z = DIGITS[a]
    u, v, w = DIGITS[b]
    return (x-u) % P + P*((y-v) % P) + P*P*((z-w) % P)


def times_t(a):
    # T^3 = -T-4 in F11[T]/(T^3+T+4).
    x, y, z = DIGITS[a]
    return (-4*z) % P + P*((x-z) % P) + P*P*y


def times_t_plus(a, c):
    b = times_t(a)
    return sum(((x + c*y) % P)*P**j
               for j, (x, y) in enumerate(zip(DIGITS[b], DIGITS[a])))


def powers_of_generator():
    for c in range(P):
        values = []
        a = 1
        while True:
            values.append(a)
            a = times_t_plus(a, c)
            if a == 1 or len(values) == Q-1:
                break
        if a == 1 and len(values) == Q-1 and len(set(values)) == Q-1 and 0 not in values:
            return c, values
    raise AssertionError("no generator of the selected shape")


def main():
    c, powers = powers_of_generator()
    logs = {a: i for i, a in enumerate(powers)}
    def mul(a, b):
        return 0 if not (a and b) else powers[(logs[a]+logs[b]) % (Q-1)]
    def div(a, b):
        assert b != 0
        return 0 if not a else powers[(logs[a]-logs[b]) % (Q-1)]
    slopes = powers[::(Q-1)//14]
    assert len(slopes) == 14 and slopes[0] == 1
    def adjacent(point, other):
        dx, dy = (sub(a, b) for a, b in zip(point, other))
        return dx != 0 and dy != 0 and (logs[dx]-logs[dy]) % ((Q-1)//14) == 0

    off = set()
    for r, s in permutations(slopes[1:], 2):
        y = div(sub(1, s), sub(r, s))
        off.add((mul(r, y), y))
    off = sorted(off)
    assert len(off) == 156
    assert all(x != y and adjacent((x,y),(0,0)) and adjacent((x,y),(1,1)) for x,y in off)
    # For each off-diagonal point, its full diagonal neighbor set is indexed by
    # the thirteen slopes other than 1 and contains the two anchor coordinates.
    diagonal = []
    for x, y in off:
        neighbors = {div(sub(x, mul(r, y)), sub(1,r)) for r in slopes[1:]}
        assert len(neighbors) == 13 and {0,1} <= neighbors
        diagonal.append(neighbors)
    neighbors = [{j for j, other in enumerate(off) if j != i and adjacent(point, other)}
                 for i, point in enumerate(off)]
    # Enumerate each nonempty clique of off-diagonal points once in index order.
    # All common diagonal neighbors can be adjoined simultaneously.
    histogram, witnesses = Counter(), {}
    def visit(clique, remaining, diag):
        size = len(clique) + len(diag)
        histogram[(len(clique), len(diag))] += 1
        witnesses.setdefault(size, (clique, diag))
        for j in sorted(remaining):
            visit(clique+(j,), {k for k in remaining & neighbors[j] if k > j}, diag & diagonal[j])
    for i in range(len(off)):
        visit((i,), {j for j in neighbors[i] if j > i}, diagonal[i])
    best = max(witnesses)
    chosen, diag = witnesses[best]
    complete = [off[j] for j in chosen]+[(t,t) for t in sorted(diag)]
    assert {0,1} <= diag and all(adjacent(a,b) for a,b in permutations(complete,2))
    print("field generator T+", c)
    print("non-diagonal thirds",len(off))
    print("off-diagonal degrees", sorted(Counter(map(len,neighbors)).items()))
    print("cliques by number of off-diagonal sites and common diagonal sites")
    print(sorted(histogram.items()))
    print("largest normalized non-diagonal clique",best)
    print("witness",complete)


if __name__ == "__main__":
    main()

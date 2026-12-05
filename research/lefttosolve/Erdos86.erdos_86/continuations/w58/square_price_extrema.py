"""Check the signed-price formulas, regular seed lifts, and all Q3 graphs."""
from fractions import Fraction
from itertools import combinations
from signed_square_prices import geometry, measure


def mask_bit(mask, dimension, vertex, axis):
    low = vertex & ((1 << axis) - 1)
    slot = (axis << (dimension - 1)) + low + ((vertex >> (axis + 1)) << axis)
    return (mask >> slot) & 1


def pair_choice(vertex, axis, offset, active_end):
    local = (axis-offset) % 2
    first = axis-local
    outside = vertex & ((1 << active_end)-1) & ~(3 << first)
    return outside.bit_count() % 2 == local


def regular_graph(dimension, degree):
    if 2*degree <= dimension:
        return lambda x,i: i < 2*degree and pair_choice(x, i, 0, dimension)
    seed_dim = 3 if dimension % 2 else 4
    assert dimension >= seed_dim and degree == seed_dim-1+(dimension-seed_dim)//2
    missing = 0xc3 if seed_dim == 3 else 0x18241881

    def retained(x, i):
        if i < seed_dim:
            return not mask_bit(missing, seed_dim, x % (1 << seed_dim), i)
        return pair_choice(x, i, seed_dim, dimension)

    return retained


def verify_regular(n, r):
    adjacent = regular_graph(n, r)
    rows = []
    for v in range(1 << n):
        occupied = sum(1 << i for i in range(n) if adjacent(v, i))
        assert occupied.bit_count() == r
        rows.append(occupied)
    empty = opposite = total = 0
    for x, row in enumerate(rows):
        for i in range(n):
            assert (row ^ rows[x ^ (1 << i)]) & (1 << i) == 0
        for i,j in combinations(range(n), 2):
            if x & ((1 << i) | (1 << j)):
                continue
            a = ((row >> i) & 1) + ((rows[x ^ (1 << j)] >> i) & 1)
            b = ((row >> j) & 1) + ((rows[x ^ (1 << i)] >> j) & 1)
            assert a+b < 4
            empty += a+b == 0
            opposite += (a,b) in ((0,2),(2,0))
            total += 1
    assert total == n*(n-1)*(1 << n)//8
    assert (empty-opposite)*n*(n-1) == total*((2*r-n)**2-n)
    if 2*r <= n:
        inactive = n-2*r
        assert empty == inactive*(inactive-1)//2 * (1 << (n-2))
        assert opposite == r*(1 << (n-2))
    return total


def scalar(n, degree, price):
    return Fraction(degree,n)+price*Fraction((2*degree-n)**2-n,n*(n-1))


def main():
    faces = 0
    for n in range(2, 13):
        degrees = list(range(n//2+1))
        if n >= 3:
            degrees.append(n//2+1)
        for r in degrees:
            faces += verify_regular(n,r)
    print("Q2 through Q12 regular constructions checked on", faces, "coordinate squares")
    stars, masks = geometry(3)
    pts = {point for g in range(1 << 12) if (point := measure(g,3,stars,masks)) is not None}
    prices = {Fraction(t,8) for t in range(-16,33)}
    for price in prices:
        assert min(p+price*s for p,s in pts) == min(scalar(3,r,price) for r in range(2))
        if price >= Fraction(1,4):
            assert max(p-price*s for p,s in pts) == Fraction(2,3)+price/3
    count = 0
    for n in range(3,101):
        for ratio in (Fraction(1,12), Fraction(1,8), Fraction(1,4), Fraction(2,5), Fraction(1)):
            p = ratio*(n-1)
            if n%2:
                if ratio < Fraction(1,8):
                    continue
                expected = Fraction(n+1,2*n)+p/n
            else:
                expected = Fraction(1,2)+p/(n-1)+max(0, Fraction(1,n)-4*p/(n*(n-1)))
            assert max(scalar(n,r,-p) for r in range(n+1)) == expected
            count += 1
    print("Q3 exact graph price comparisons", len(prices),
          "integer high-price comparisons through Q100", count)


if __name__ == "__main__":
    main()

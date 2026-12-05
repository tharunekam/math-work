"""Check nilpotent group programs and the non-nilpotent Boolean encoding."""
from collections import Counter
from itertools import permutations
from random import Random


def dihedral(g, h):
    # r^a s^b with sr = r^-1 s.
    a,b = g % 4, g // 4
    c,d = h % 4, h // 4
    return (a + (-1 if b else 1)*c) % 4 + 4*(b ^ d)


def test_nilpotent():
    rng = Random(86)
    dimensions = 9
    degrees = Counter()
    for _ in range(64):
        instructions = [(rng.randrange(dimensions), rng.randrange(8), rng.randrange(8))
                        for _ in range(80)]
        coefficients = []
        for x in range(1 << dimensions):
            v = 0
            for i,a,b in instructions:
                v = dihedral(v, b if (x >> i) & 1 else a)
            coefficients.append(1 << v)
        # A byte encodes the eight group-algebra coordinates over F_2.
        for j in range(dimensions):
            for x in range(1 << dimensions):
                if x & (1 << j):
                    coefficients[x] ^= coefficients[x ^ (1 << j)]
        degree = max(i.bit_count() for i,c in enumerate(coefficients) if c)
        assert degree <= 7
        degrees[degree] += 1
    return sorted(degrees.items())


def test_universal():
    group = list(permutations(range(3)))
    e = (0,1,2)
    cycle, swap = (1,2,0), (1,0,2)

    def mul(a,b):
        return tuple(a[i] for i in b)

    def inv(a):
        return next(b for b in group if mul(a,b)==e)

    def inverse_word(w):
        return [(i,inv(a),inv(b)) for i,a,b in reversed(w)]

    def word(point, n):
        def letter(i, g):
            return [(i,e,g)] if (point>>i)&1 else [(i,g,e)]
        w = letter(0,cycle)
        for i in range(1,n):
            z = letter(i,swap)
            w = inverse_word(w)+inverse_word(z)+w+z
        return w

    def run(w,x):
        v = e
        for i,a,b in w:
            v = mul(v, b if (x>>i)&1 else a)
        return v

    for n in range(1,7):
        for point in range(1 << n):
            w = word(point,n)
            for x in range(1 << n):
                assert run(w,x)==(cycle if x==point else e)
    atoms = [word(point,3) for point in range(8)]
    for table in range(256):
        w = [instruction for y in range(8) if (table>>y)&1 for instruction in atoms[y]]
        for x in range(8):
            assert run(w,x)==(cycle if (table>>x)&1 else e)
    print("S3 singleton inputs checked",sum(4**k for k in range(1,7)))
    print("S3 three-variable truth tables verified",256)


if __name__ == "__main__":
    print("D8 group-algebra degrees on 64 repeated 80-instruction programs",test_nilpotent())
    test_universal()

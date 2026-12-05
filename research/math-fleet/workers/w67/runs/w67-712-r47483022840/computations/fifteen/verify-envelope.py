"""Check both inequalities of the exact deletion recurrence after order fifteen."""
from fractions import Fraction

POLYNOMIALS = [
    (275, 589, 420, 100), (338, 676, 450, 100),
    (410, 769, 480, 100), (492, 868, 510, 100),
    (584, 973, 540, 100), (687, 1084, 570, 100),
    (801, 1201, 600, 100), (927, 1324, 630, 100),
    (1066, 1453, 660, 100), (1218, 1588, 690, 100),
]

def add(a, b):
    size = max(len(a), len(b))
    return tuple((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                 for i in range(size))

def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return tuple(out)

def scale(s, a):
    return tuple(s*x for x in a)

def shift(a):
    out = (0,)
    for c in reversed(a):
        out = add((c,), mul((1, 1), out))
    return out

def same(a,b):
    return all(x == 0 for x in add(a, scale(-1,b)))

def main():
    assert POLYNOMIALS[0][0] == 275
    for i, p in enumerate(POLYNOMIALS):
        d = (13+i, 10)
        nxt = POLYNOMIALS[i+1] if i < 9 else shift(POLYNOMIALS[0])
        rem = add(mul((16+i,10),p),scale(-1,mul(d,nxt)))
        complement = add(d,scale(-1,rem))
        assert all(x >= 0 for x in rem)
        assert complement[0] > 0 and all(x >= 0 for x in complement)
        print(f"residue {i}: remainder {rem[:2]}, denominator {d}")
    choose = scale(Fraction(1,6),mul(mul((15,10),(14,10)),(13,10)))
    assert same(scale(5,POLYNOMIALS[0]), add(scale(3,choose),(10,10)))
    assert all(x >= 0 for x in add(choose,(-1,-2,-1)))
    print("All ten polynomial division identities and limit comparison passed.")

if __name__ == "__main__":
    main()

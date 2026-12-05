from math import isqrt

def tri(n):
    return n * (n + 1) // 2

def residues(r):
    two = 2 ** (r + 1)
    five = 5 ** r
    modulus = two * five
    return sorted({(a + two * ((b - a) * pow(two, -1, five) % five)) % modulus
                   for a in (0, -1) for b in (0, -1)})

for r in range(1, 501):
    x, h = 10**r, 5**r
    f = 18 * x * x
    half_width_twice = (12 * x - h) * (h - 1)
    classes = residues(r)
    assert len(classes) == 4
    assert all(tri(s) % x == 0 for s in classes)
    candidates = sorted({s + k*2*x for s in classes for k in range(2,5)})
    assert [j for j in candidates if 2*abs(tri(j)-f) < half_width_twice] == [6*x-1,6*x]
    assert tri(6*x-1) == f-3*x and tri(6*x) == f+3*x
    assert sum(a != b for a,b in zip(str(f), str(tri(6*x)))) == 1
    if r <= 3:
        assert classes == [s for s in range(2*x) if tri(s) % x == 0]
print("Four CRT classes, both distance bounds and unique nearby positive target: passed r=1..500.")
print("Residue classes independently enumerated at r=1,2,3.")

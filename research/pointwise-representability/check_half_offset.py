"""Independent integer checks for the two odd-root slope examples."""
from math import gcd, isqrt

checked = 0
for b in range(257):
    r = 3**b
    for d in range(257):
        s = 5**d
        offset = r*r + s*s
        positive = 7*(offset//2)
        negative = 23*(offset//2)
        x = (r+3*s)//2
        y = abs(3*r-s)//2
        assert positive == offset + x*x + y*y
        assert (positive-offset)//gcd(positive,offset) == 5
        assert (negative-offset)//gcd(negative,offset) == 21
        if b%2 == d%2:
            assert positive%8 == negative%8 == 7
        checked += 1
print(checked, "pairs checked; all witness identities and residual reductions passed.")

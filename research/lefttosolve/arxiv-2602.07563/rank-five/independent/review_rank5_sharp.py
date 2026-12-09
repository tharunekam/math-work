"""Independent square endpoint and coefficientwise derivative transport for rank five."""
from fractions import Fraction
from math import ceil, comb, factorial
from pathlib import Path
from subprocess import run
import json
import sys

from sympy import Matrix, Poly, ZZ, symbols

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "wastlund-rank5"))
from rank5_coefficients import offset

d = 10
x = symbols("x")
data = offset()
poly = Poly(sum(c * x**i for i, c in enumerate(data[0, 0])), x, domain=ZZ).primitive()[1]
receipt = json.loads((Path(__file__).resolve().parents[1] / "wastlund-rank5/SHARP_RANK5_RECEIPT.json").read_text())
assert list(map(int, reversed(poly.all_coeffs()))) == receipt["square_primitive_low_to_high"]
a, b = (Fraction(receipt[k]) for k in ("left", "right"))
lo, hi = (Fraction(receipt[k]) for k in ("lo", "hi"))
assert a < lo < hi < b and poly.eval(lo) > 0 > poly.eval(hi)
assert poly.count_roots(a, b) == 1 and poly.diff().count_roots(a, b) == 0 and poly.diff().eval(a) < 0
poles = sorted({Fraction((5-i)*(5-j),5*(5-i-j)) for i in range(5) for j in range(5-i)})
assert poles == [Fraction(1),Fraction(16,15),Fraction(6,5),Fraction(8,5),Fraction(9,5)]
assert all(not a <= t <= b for t in poles)

def transform(c, num, den):
    # (s-1)^k (s+1)^(10-k) via binomial and polynomial multiplication
    A = sum((Poly(x-1,x)**k)*(Poly(x+1,x)**(d-k)) * (ck*num**k*den**(d-k))
            for k,ck in enumerate(c))
    return [int(A.nth(d-i)) for i in range(d+1)]

def hurwitz(c, j):
    return Matrix(j,j,lambda i,k:c[1+2*k-i] if 0 <= 1+2*k-i < len(c) else 0).det(method="bareiss")

def sign(v):
    return (v>0) - (v<0)

# A rational radius strictly above the proposed extremum. The exact square
# Routh first column has one sign change, so just one root lies inside it.
upper_square = transform(list(map(int,reversed(poly.all_coeffs()))), b.numerator,b.denominator)
sq_minors = [int(hurwitz(upper_square,j)) for j in range(1,d+1)]
sq_signs = [sign(upper_square[0]), sign(sq_minors[0])] + [sign(z*y) for z,y in zip(sq_minors[1:],sq_minors)]
assert sum(s!=t for s,t in zip(sq_signs,sq_signs[1:])) == 1 and 0 not in sq_signs

# Check every signed coefficient without the large global derivative cap.
# H(M,N) bounds the entrywise coefficients and H*10 bounds their derivatives.
# Compare D*Delta_canonical(q) against j*j!*10*H^j coefficient by coefficient.
D = 2**int(sys.argv[2])
A = lo.numerator*D//lo.denominator
q = Fraction(A,D)
assert q <= lo < hi < Fraction(A+1,D)
qdata = {ij:transform(c,A,D) for ij,c in data.items()}
# Bound separately on 1 <= r <= 21/20. Expand each coefficient in r-1.
kernels=[Poly(x-1,x)**k*Poly(x+1,x)**(d-k) for k in range(d+1)]
def local_envelope(c):
    max_entry=0
    for i in range(d+1):
        v=[c[k]*int(kernels[k].nth(d-i)) for k in range(d+1)]
        center=[sum(v[k]*comb(k,l) for k in range(l,d+1)) for l in range(d+1)]
        value=sum(abs(t)*Fraction(1,20)**l for l,t in enumerate(center))
        slope=sum(l*abs(t)*Fraction(1,20)**(l-1) for l,t in enumerate(center) if l)
        max_entry=max(max_entry,value,slope/d)
    return ceil(max_entry)
assert 1<a<b<Fraction(21,20)
H={ij:local_envelope(c) for ij,c in data.items()}
original_T=sum(2**d*sum(abs(v)*2**k for k,v in enumerate(c)) for c in data.values())
values = [qdata[ij][k] for k in range(d+1) for ij in sorted(qdata)]
C = sum(H.values())*D**d
L = d*d*factorial(d)*original_T**d
assert original_T==int(receipt["T"]) and L==int(receipt["L"]) and L*(hi-lo)<=Fraction(1,16)
# Every digit of a rescaled difference is bounded in magnitude by the sum
# below, by the coefficient l1 product inequality for determinant expansion.
bound=(D+d*d)*factorial(d)*C**d
width=64*((2*bound).bit_length()//64+1)
payload=" ".join(map(str,[d,width,D]+values+[H[ij]*D**d for ij in sorted(H)]))+"\n"
ans=run([sys.argv[1]],input=payload,text=True,capture_output=True,check=True)
rows=[list(map(int,line.split())) for line in ans.stdout.splitlines()]
assert [r[0] for r in rows]==list(range(d+1))
assert all(count==(d*max(1,j)+1)**2-(j==0) and neg==0 for j,count,neg in rows), rows
print(json.dumps(dict(exact_arithmetic=True,square_sturm_root_count=1,square_derivative_sturm_count=0,
    square_routh_first_column_at_upper=sq_signs,square_poles=list(map(str,poles)),
    dyadic_denominator_bits=int(sys.argv[2]),q=str(q),balanced_digit_width=width,
    strictly_positive_robust_margins=rows),indent=2))

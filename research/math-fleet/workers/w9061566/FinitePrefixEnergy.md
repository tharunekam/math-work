# Exact size bound for a set of diameter 328 with ordered representation cap seven

Let T be any subset of {0,…,328}. If R(s)=#{(a,b)∈T²:a+b=s}≤7 for all s, then |T|≤55. This bound uses no coverage assumption and excludes the size band 56 through 63 in the finite Erdős 28 child. The two sizes 54 and 55 require a further argument.

For larger T one can retain any 56 of its elements, preserving the representation cap. Assume therefore k=56. Put d_h=#{(a,b)∈T²:b−a=h}, for h=1,…,328, and P=k(k−1)/2. Then Σ d_h=P. Counting solutions to a+b=c+d by sums and differences gives the exact additive energy E=Σ_s R(s)²=k²+2Σ_h d_h².

Even R belong to {0,2,4,6} and satisfy R²≤6R. Odd R occur exactly at s=2a with a∈T. They satisfy R²≤6R+7. The smallest and largest sums both have R=1, saving twelve each in this last estimate. Hence E≤6k²+7k−24=19184.

For a vector u on the cyclic group of order m, let C(u)_h=Σ_j u_j u_{j+h}, with cyclic indices. The matrix (C(u)_{a−b}) indexed by T is positive semidefinite, since its quadratic form is a sum of squares of translates. In particular if v=C(u)/C(u)_0 then k+2Σ_h v_h d_h≥0 and v_0=1. For each of four even moduli m=448,188,120,88 take the triangular integer vector b_j=m−4min(j,m−j), 0≤j<m, and use v_m=C(C(b))/C(C(b))_0.

Take the four nonnegative coefficients λ_m=4,8/5,9/10,4/5 respectively and let t=21/2. For each h put w_h=t+Σ_m λ_m v_m(h). For every nonnegative integer d,
`d²≥w_h d−max_{j≥0,integer}(w_h j−j²)`.
The maximum is obtained at j=max(0, floor((w_h+1)/2)). Summing and using the four positive semidefinite inequalities gives
`E≥k²+2tP−kΣ_m λ_m−2Σ_h max_j(w_h j−j²)`.
The fraction on the right is
`886738063412389592819354543399429602035139742 / 46211118690985199574157481046719486031175`, strictly between 19188 and 19189. This contradicts the upper bound.

The companion Python script `finite_prefix_energy.py` evaluates the rational certificate from its definitions with the standard library. It searches neither sets nor Fourier coefficients.

For comparison there is a single-weight test that already excludes size 57. For m=452 the weights v_h=452−4min(h,452−h), 1≤h≤328, are the cyclic autocorrelations of the vector with its first 226 entries +1 and its last 226 entries −1. Thus Σ v_h d_h≥−452k/2. Their sum is −25544 and the sum of their squares is 22978944. With m₁=−25544/328, V=22978944−328m₁², centered Cauchy–Schwarz gives E≥k²+2(P²/328+(−452k/2−m₁P)²/V) for k=57, since the correlation numerator is then positive. This yields E>19963 while the universal upper bound 6k²+7k equals 19893.

## Exact verifier

```python
"""Exact rational energy certificate for a 56-element subset of [0,328]."""
from fractions import Fraction as Q

def autocorrelation(v):
    n = len(v)
    return [sum(x*v[(j+h) % n] for j,x in enumerate(v)) for h in range(n)]

def kernel(n):
    tri = [n - 4*min(j,n-j) for j in range(n)]
    a = autocorrelation(autocorrelation(tri))
    return [Q(x,a[0]) for x in a]

def energy(k, coeffs, offset):
    p = k*(k-1)//2
    vs = [(kernel(m),lam) for m,lam in coeffs]
    bound = offset*p - Q(k,2)*sum(lam for v,lam in vs)
    for h in range(1,329):
        w = offset + sum(lam*v[h % len(v)] for v,lam in vs)
        j = max(0,(w+1)//2)
        bound -= w*j-j*j
    return k*k + 2*bound

if __name__ == '__main__':
    coeffs = [(448,Q(4)),(188,Q(8,5)),(120,Q(9,10)),(88,Q(4,5))]
    e = energy(56,coeffs,Q(21,2))
    upper = 6*56**2+7*56-24
    assert 19188 < e < 19189 and upper==19184
    print("lower =",e,"\nupper =",upper)
```

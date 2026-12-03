"""Exact positive Newton-matrix realizations of small matching numerators."""
from fractions import Fraction
from math import perm
from hashlib import sha256
from trace_routh import disk_polynomial, power_sums


def data(k,m,n,N):
    p = disk_polynomial(k,m,n)
    aux = [c / perm(N,j) for j,c in enumerate(p)]
    return p, power_sums(aux,N)


def verify_polynomial(p, x, N):
    # The characteristic polynomial of the r-by-r leading principal block,
    # stored as det(I-uD_r). See positive-realization.md for the recurrence.
    polynomials = [[Fraction(1)]]
    for r in range(N):
        # Formula f_(r+1)(t) = t f_r(t) - sum_j (r)_j x_(j+1) f_(r-j)(t).
        cur = polynomials[-1] + [Fraction(0)]
        for j in range(r+1):
            factor = perm(r,j)*x[j]
            for l, coeff in enumerate(polynomials[r-j]):
                cur[l+j+1] -= factor*coeff
        polynomials.append(cur)
    assert polynomials[-1] == p+[0]*(N+1-len(p))


def main():
    for k,m,n,N in [(3,3,3,3),(4,4,4,68),(5,5,5,282)]:
        p,x = data(k,m,n,N)
        assert min(x) > 0
        if N <= 68:
            verify_polynomial(p,x,N)
        else:
            # Check the Newton series by the independent ordinary exponential recurrence.
            # Its first N+1 coefficients uniquely determine the characteristic polynomial.
            h=[Fraction(1)]
            for j in range(1,N+1):
                total=sum(x[r-1]*h[j-r] for r in range(1,j+1))
                h.append(-total/j)
                assert h[j]*perm(N,j) == (p[j] if j<len(p) else 0)
        # Python's decimal conversion limit is independent of exact arithmetic. For the
        # digest use bytes, with explicit lengths, to avoid any dependency on that limit.
        digest=sha256()
        for q in x:
            for v in (q.numerator,q.denominator):
                b=v.to_bytes((v.bit_length()+7)//8,'big')
                digest.update(len(b).to_bytes(4,'big')+b)
        print(f'k=m=n={k} Hessenberg dimension {N}: {N} strictly positive bands; '
              f'characteristic polynomial verified; SHA256={digest.hexdigest()}',flush=True)
    _, x=data(4,4,11,68)
    neg=next(i for i,v in enumerate(x,1) if v<0)
    print('Fixed dimension 68 fails nonnegativity at (4,4,11), band',neg)


if __name__ == '__main__':
    main()

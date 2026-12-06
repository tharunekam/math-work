"""Certified Euler moments and a Christoffel-kernel obstruction at x=3/4.

All intervals use integer endpoints on a common binary grid.  No oracle for
zeta, logarithms, floating point arithmetic or matrix eigenvalues is used.
"""
from fractions import Fraction as F
from math import comb
import json
import sys

EXTENDED = __name__ == "__main__" and sys.argv[1:] == ["--extended"]
if __name__ == "__main__" and sys.argv[1:] and not EXTENDED:
    raise SystemExit("usage: python euler-moment-kernel.py [--extended]")
if EXTENDED:
    MAX_N, P, ORDER, BITS, OUT_BITS = 64, 4096, 142, 2208, 540
    DEGREES = (8, 16, 24, 32, 40, 48, 56, 64)
else:
    MAX_N, P, ORDER, BITS, OUT_BITS = 16, 1024, 48, 640, 154
    DEGREES = (2, 4, 6, 8, 10, 12, 14, 16)
B = 1 << BITS


def ceildiv(a, b):
    return -((-a) // b)


def grid(a, b=1):
    return (a * B // b, ceildiv(a * B, b))


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def scale(x, a, b=1):
    lo, hi = x if a >= 0 else x[::-1]
    return a * lo // b, ceildiv(a * hi, b)


def posmul(x, y):
    assert x[0] >= 0 and y[0] >= 0
    return x[0] * y[0] // B, ceildiv(x[1] * y[1], B)


def log_ratio(a, b):
    if a < b:
        return scale(log_ratio(b, a), -1)
    if a == b:
        return 0, 0
    assert a <= 2 * b
    y = grid(a-b, a+b)
    yy = posmul(y, y)
    term, total, j = y, (0, 0), 0
    while term[1] > 2:
        total = add(total, scale(term, 2, 2*j+1))
        term = posmul(term, yy)
        j += 1
    # The untouched atanh series is bounded by 2*term/(1−1/9).
    return total[0], total[1] + 3*term[1]


def exp_negative(log_x):
    # Invert exp(z), z≥0.  Its positive Taylor tail is geometric beyond 2z.
    z = scale(log_x, -1)
    assert 0 <= z[0] <= z[1] < 8*B
    term = total = (B, B)
    for j in range(1, 2*BITS):
        term = scale(posmul(term, z), 1, j)
        total = add(total, term)
        if j >= 16 and term[1] <= 2:
            break
    else:
        raise ArithmeticError("exponential tail did not contract")
    return B*B // (total[1]+term[1]), ceildiv(B*B, total[0])


def primes_to(limit):
    sieve = bytearray([1])*(limit+1)
    sieve[:2] = bytes(2)
    for p in range(2, limit+1):
        if sieve[p]:
            yield p
            for m in range(p*p, limit+1, p):
                sieve[m] = 0


def mobius(n):
    sign = 1
    for p in primes_to(n):
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            sign = -sign
    return sign


def log_zeta(s, weights):
    # Euler transformation of eta(s), truncated after BITS outer terms.
    lo = hi = 0
    for k, coeff in enumerate(weights):
        denominator = (k+1)**s
        lo += coeff*B // denominator
        hi += ceildiv(coeff*B, denominator)
    eta = lo//B, ceildiv(hi, B)+1
    # Truncation remainder is in [0,2^(−BITS)].
    z = scale(eta, 1 << (s-1), (1 << (s-1))-1)
    return log_ratio(z[0], B)[0], log_ratio(z[1], B)[1]


def reciprocal_prime_tails(primes):
    # Euler-transformed eta weights = signed cumulative binomial tails.
    weights, tail = [], 1 << BITS
    for k in range(BITS):
        tail -= comb(BITS, k)
        weights.append((-1)**k * tail)
    euler_logs = {}
    for s in range(2, ORDER+1):
        value = log_zeta(s, weights)
        for p in primes:
            ps = p**s
            value = add(value, log_ratio(ps-1, ps))
        euler_logs[s] = value
    result = {}
    for k in range(2, ORDER+1):
        value = (0, 0)
        for m in range(1, ORDER//k+1):
            value = add(value, scale(euler_logs[k*m], mobius(m), m))
        # Sum omitted |log zeta_{p>P}(km)|/m ≤ 4 P^(−ORDER).
        error = ceildiv(4*B, P**ORDER)
        result[k] = value[0]-error, value[1]+error
    return result


def moment(j, primes, tails):
    if j == 0:
        return B, B
    value = (0, 0)
    for p in primes:
        den = p**(j+1)
        value = add(value, log_ratio(den-p**j+(p-1)**j, den))
    # f(z)=1+z((1−z)^j−1); d[k]=k*[z^k]log f(z).
    f = [1, 0] + [(-1)**(k-1)*comb(j,k-1) if k-1 <= j else 0
                   for k in range(2, ORDER+1)]
    d = [0]*(ORDER+1)
    for k in range(1, ORDER+1):
        d[k] = k*f[k] - sum(d[i]*f[k-i] for i in range(1,k))
        if k >= 2:
            value = add(value, scale(tails[k], d[k], k))
    # Cauchy at |z|=1/(2j) gives |[z^k]log f|≤(2j)^k.
    # Sum over p>P and k>ORDER using all integers and the integral test.
    error = ceildiv(2*B*P*(2*j)**(ORDER+1), ORDER*P**(ORDER+1))
    return exp_negative((value[0]-error, value[1]+error))


def matvec(matrix, vector):
    return [sum(a*b for a,b in zip(row, vector)) for row in matrix]


def approximate_inverse(matrix, unit, bits):
    # The rounded solve proposes an inverse; the caller verifies the residual.
    n = len(matrix)
    V = 1 << bits
    a = [[x*(V//unit) for x in row]+[V*int(i==k) for k in range(n)]
         for i,row in enumerate(matrix)]
    for k in range(n):
        pivot_row = max(range(k,n), key=lambda j:abs(a[j][k]))
        a[k],a[pivot_row] = a[pivot_row],a[k]
        pivot = a[k][k]
        if not pivot:
            raise ArithmeticError("rounded solver pivoted at zero")
        a[k]=[(x << bits)//pivot for x in a[k]]
        for i,row in enumerate(a):
            if i!=k and row[k]:
                coeff=row[k]
                a[i]=[x-((coeff*y) >> bits) for x,y in zip(row,a[k])]
    C = [row[n:] for row in a]
    columns = list(zip(*C))
    residual_norm = max(sum(abs(int(i==j)*unit*V-sum(x*y for x,y in zip(row,col)))
                            for j,col in enumerate(columns)) for i,row in enumerate(matrix))
    if residual_norm>=unit*V:
        raise ArithmeticError("rounded inverse residual does not enclose zero")
    inverse_norm=F(unit*max(sum(abs(x) for x in row) for row in C),
                   unit*V-residual_norm)
    return C, V, inverse_norm

def output_interval(lo, hi):
    d = 10**10
    return [str(lo.numerator*d//lo.denominator),
            str(ceildiv(hi.numerator*d,hi.denominator))]


def spectral(n, moments):
    U=1 << OUT_BITS
    rounded=[(lo+hi)*U//(2*B) for lo,hi in moments[:2*n-1]]
    delta=max(max(abs(F(lo,B)-F(a,U)),abs(F(hi,B)-F(a,U)))
              for (lo,hi),a in zip(moments,rounded))
    A=[[rounded[i+j] for j in range(n)] for i in range(n)]
    C,V,kappa=approximate_inverse(A,U,2*OUT_BITS+160)
    eta=n*delta*kappa
    if eta>=1:
        raise ArithmeticError("insufficient precision for the Hankel matrix")
    vector_scale=4**(n-1)
    def enclose(v):
        u=matvec(C,v)
        Au=matvec(A,u)
        lower=F(sum(u_i*(2*U*V*v_i-p_i) for u_i,v_i,p_i in zip(u,v,Au)),
                U*V**2*vector_scale**2)
        residual=sum((U*V*v_i-p_i)**2 for v_i,p_i in zip(v,Au))
        upper=lower+kappa*F(residual,(U*V*vector_scale)**2)
        return lower/(1+eta),upper/(1-eta)
    v=[3**j*4**(n-1-j) for j in range(n)]
    vp=[0]+[j*3**(j-1)*4**(n-j) for j in range(1,n)]
    klo,khi=enclose(v)
    wlo,whi=enclose(vp)
    return {"n":n,"K":output_interval(klo,khi),
            "W_over_K_cubed":output_interval(wlo/khi**3,whi/klo**3),
            "relative_matrix_error_upper":output_interval(0*eta,eta)[1]}


def main():
    primes = list(primes_to(P))
    tails = reciprocal_prime_tails(primes)
    moments = [moment(j,primes,tails) for j in range(2*MAX_N-1)]
    assert all(hi>=lo>0 for lo,hi in moments)
    # Independent exact a1=6/π² regression using Machin's identity.
    def atan(q):
        lo = hi = 0
        for k in range(BITS):
            den = (2*k+1)*q**(2*k+1)
            v = grid((-1)**k, den)
            lo,hi = lo+v[0],hi+v[1]
            if den > B*B:
                return lo-1,hi+1
        raise ArithmeticError("arctangent tail")
    pi = add(scale(atan(5),16),scale(atan(239),-4))
    exact_lo=6*B**3//pi[1]**2
    exact_hi=ceildiv(6*B**3,pi[0]**2)
    assert max(exact_lo,moments[1][0])<=min(exact_hi,moments[1][1])
    # Direct finite products with the full omitted first-moment allowance.
    for j in (2, 7, 15, 30):
        product = (B, B)
        for p in primes_to(10000):
            den = p**(j+1)
            product = posmul(product, grid(den-p**j+(p-1)**j, den))
        assert product[0]-ceildiv(B*j,10000) <= moments[j][1]
        assert moments[j][0] <= product[1]
    result = {"center":"3/4","prefix":P,"tail_order":ORDER,"binary_precision":BITS,
              "output_denominator":"10000000000","exact_a1_regression":True,
              "largest_moment_width_times_2_to_150":max(ceildiv((hi-lo)*2**150,B)
                                                       for lo,hi in moments),
              "records":[spectral(n,moments) for n in DEGREES],
              "root_verdict":None}
    if EXTENDED:
        result["largest_moment_width_times_2_to_300"] = max(
            ceildiv((hi-lo)*2**300,B) for lo,hi in moments)
        result["direct_prefix_regression"] = {"cutoff":10000,"moments":[2,7,15,30]}
    print(json.dumps(result,indent=2))

if __name__=="__main__":
    main()

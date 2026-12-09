"""Exact finite polynomial proof for the small matching sizes in the r=2 bound."""
from functools import reduce
from operator import mul
from sympy.polys.domains import QQ
from sympy.polys.rings import ring


ring_x, x = ring("x", QQ)


def numerator(k):
    m = x + k
    product = reduce(mul, (m - j for j in range(1, k)), ring_x.one)
    us = [ring_x.zero] + [product.exquo(m-j) for j in range(1,k)]
    ws = [ring_x.zero]
    partial = ring_x.zero
    for s in range(1, k):
        partial += s * us[s]
        ws.append(partial * QQ(1, s*(s+1)))
    fs = [QQ.zero]*(k+1)
    gs = [QQ.zero]*(k+1)
    for s in range(k, 1, -1):
        fs[s-1] = QQ(s-1,s+1)*fs[s]+(s-1)
        gs[s-1] = QQ((s-1)**2,s*(s+2))*gs[s]+QQ(2*(s-1)**2,s+1)*fs[s]
    variance = ring_x.zero
    poles = ring_x.zero
    for s in range(1, k+1):
        variance += (s-1)*(m-s+1)*ws[s-1]**2
        if s == k:
            continue
        variance += m*ws[s]**2*QQ(1,s+1)*fs[s]
        variance += m*ws[s-1]**2*QQ(s-1,s*(s+1))*fs[s]
        variance += (us[s]-ws[s])**2*(gs[s]*QQ(1,s*(s+2)) + m*fs[s]*QQ(1,s*(s+1)))
        poles += (m*us[s])**2*sum(QQ(h,s+h)**2 for h in range(1,k-s+1))
    return poles-variance, product


def ghost_gap(k, m):
    """Order-two ghost recurrence, independent of the pending-particle formula."""
    original = {(0, 0): [QQ.one, QQ.zero, QQ.zero]}
    zeros = [QQ.zero]*3
    for i in range(1,k+1):
        tau = QQ(m,i)
        for j in range(i+1):
            a = original.get((i-1,j), zeros)
            b = original.get((i-1,j-1), zeros)
            left = original.get((i,j-1), zeros)
            out = []
            for h in range(3):
                if j==i:
                    value = b[h] + (tau*left[h-1] if h else 0)
                else:
                    value = a[h]/(m-j) + b[h]
                    if h:
                        value += tau*(QQ(i-j,m-j)*out[h-1]+(i-j+1)*left[h-1])
                out.append(value)
            original[i,j]=out
    c0,c1,c2=original[k,k]
    assert c0==1
    variance=2*c2-c1**2-k
    budget=sum(QQ(m*h,(m-s)*(s+h))**2 for s in range(1,k) for h in range(1,k-s+1))
    return budget-variance


def eval_at(poly, value):
    return sum(c * QQ(value)**j for (j,), c in poly.items())


if __name__ == "__main__":
    count = checks = 0
    for k in range(2,34):
        poly, product = numerator(k)
        coefficients = [poly.get((h,), QQ.zero) for h in range(2*k-1)]
        assert all(c>0 for c in coefficients), (k, [j for j,c in enumerate(coefficients) if c<=0])
        count += len(coefficients)
        if k<=12:
            for m in (k,k+1,2*k,100*k):
                assert eval_at(poly,m-k)/eval_at(product,m-k)**2 == ghost_gap(k,m)
                checks += 1
    print("sizes 2 through 33, strictly positive coefficients:", count)
    print("independent ghost coefficient comparisons:", checks)

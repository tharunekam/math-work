"""Exact independent check: finite matching rows versus integrated Poisson spacings."""
from math import comb, factorial
import sympy as sp


def finite_rows(k, t):
    higher = {0: sp.S.One}
    for s in reversed(range(1, k)):
        n = k - s
        row = {0: sp.S.One}
        for d in range(1, n + 1):
            rate = sp.Rational(s*d*k, n)/t + 1 - sp.Rational(d, n)
            row[d] = sp.cancel((higher.get(d, 0)
                                + sp.Rational(n-d+1, k)*row[d-1])/rate)
        higher = row
    return sp.cancel(sum(higher.values()))


def integrated_product(k, t):
    # At a stage incoming I, U are cumulative integral and survival.
    # I' = I+U*f(E), U'=U*exp(-cE), f(e)=integral_0^e exp(-ch)dh.
    # For E~Exp(1), its exact mixed moment is
    # E[f(E)^p exp(-jcE)] = p! / product_{a=0}^p (1+(j+a)c).
    # Substitution y=f(e), or one integration by parts per power,
    # gives this identity continuously also at c=0.
    poly = {(0, 0): sp.S.One}
    for s in reversed(range(1, k)):
        c = (sp.Rational(k*s, 1)/t - 1)/(k-s)
        after = dict(poly)
        for (i, j), coeff in poly.items():
            key = i+1, j
            after[key] = after.get(key, 0) + coeff/k
        before = {}
        for (i, j), coeff in after.items():
            rising = sp.S.One
            for p in range(i+1):
                rising *= 1 + (j+p)*c
                key = i-p, j+p
                before[key] = before.get(key, 0) + coeff*comb(i,p)*factorial(p)/rising
        poly = {key: sp.cancel(value) for key, value in before.items()}
    # Initially I=0, U=1, so only constant-in-I terms survive.
    return sp.cancel(sum(coeff for (i, _), coeff in poly.items() if i == 0))


def main():
    real_count = nonreal_count = collisions = 0
    for k in range(1, 9):
        t_values = ({sp.Rational(1, 3), sp.Rational(7, 2), sp.Integer(k*k),
                     sp.Integer(2*k*k)} | {sp.Integer(k*s) for s in range(1, k)})
        if k <= 5:
            t_values |= {1+sp.I, 3-2*sp.I}
        for t in sorted(t_values, key=sp.default_sort_key):
            assert sp.re(1/t)>0
            v = integrated_product(k, t)
            assert sp.cancel(v-finite_rows(k,t)) == 0, (k, t)
            if t == k*k:
                assert v == sp.Rational(k**(k-1), factorial(k-1))
            if t.is_real:
                real_count += 1
            else:
                nonreal_count += 1
            collisions += sum(t == k*s for s in range(1,k))
    print("finite positive-real row/product identities:", real_count)
    print("finite nonreal row/product identities:", nonreal_count)
    print("zero-rate spacing coincidences:", collisions)
    print("physical F(0)=1 normalizations:", 8)


if __name__ == "__main__":
    main()

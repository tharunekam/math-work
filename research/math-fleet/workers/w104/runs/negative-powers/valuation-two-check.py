"""Independent jet, quotient and support checks for the valuation-two theorem."""
from math import gcd, lcm
from pathlib import Path
import runpy

field = runpy.run_path(str(Path(__file__).with_name('rational-pair-check.py')))


def pair_poly(j):
    # M_j as a polynomial in z=X^2+X, via descending coefficient elimination.
    raw = sum(1 << i for i in range(j) if i & j == i)
    out = 0
    while raw:
        degree = raw.bit_length()-1
        assert degree % 2 == 0
        i = degree//2
        out |= 1 << i
        raw ^= sum(1 << (i+k) for k in range(i+1) if k&i == k)
    return out


def symbolic_value():
    assert pair_poly(25) == sum(1 << k for k in [0,1,2,4,9,10,12])
    for j in range(1,4):
        b = 1+(1 << (4*j))
        m = pair_poly(b)
        expect = 1
        for i in range(2*j):
            expect ^= (1 << (4**i)) ^ (1 << (2*4**i))
        assert m == expect
    for c in range(1,100000,2):
        f = c+1
        assert ((5*c-1)//2%f == 0) == (c in [1,5])
    for r in range(9,1000,6):
        for t in range(4,r+2):
            assert (t-3)*(4*r+5)>4*t*(t-3)+6


def main():
    symbolic_value()
    jets = e4 = e5 = 0
    for n in [4,6,8]:
        exp,log=field['field_table'](n);mod=(1<<n)-1
        def pp(x,k):return exp[log[x]*k%mod] if x else 0
        def fm(x,y):return exp[(log[x]+log[y])%mod] if x and y else 0
        def times(l,r):
            val=[0]*6
            for i,x in enumerate(l):
                for j,y in enumerate(r[:6-i]):
                    val[i+j] ^= fm(x,y)
            return val
        def jet_power(v,k):
            acc=[1,0,0,0,0,0]
            while k:
                if k&1:acc=times(acc,v)
                v=times(v,v);k//=2
            return acc
        for a in [5,7,11,13,25,35,55]:
            for alpha in range(2,mod+1):
                beta=pp(alpha,a)
                if beta==1:continue
                order=lambda x: mod//gcd(mod,log[x])
                r=lcm(order(alpha),order(beta^1))
                if gcd(a,r)!=1:continue
                b=a+4*r
                w=[alpha,alpha,0,0,0,0]
                ca=jet_power(w,a);ca[0]^=1
                cb=jet_power(w,b);cb[0]^=1
                num,den=jet_power(ca,b),jet_power(cb,a)
                order_y=next(k for k in range(6) if num[k]!=den[k])
                assert order_y == (5 if pp(beta,4)==beta else 4)
                e4+=order_y==4;e5+=order_y==5;jets+=1
    print(f'{jets} actual ramification jets, {e4} of index four and {e5} of index five; '
          'M25, the first three exceptional quotient polynomials, 50,000 inner-degree cases, '
          'and conditional-mean bounds through r<1,000 passed.')
if __name__=='__main__':
    main()

"""Check the wild local unit expansion and Frobenius action on its leading trace polynomial."""
from math import gcd
from pathlib import Path
import runpy

helpers=runpy.run_path(str(Path(__file__).with_name('rational-pair-check.py')))
product=helpers['polynomial_mul']


def power_mod(a,k,mask):
    out=1
    while k:
        if k&1:out=product(out,a)&mask
        a=product(a,a)&mask;k>>=1
    return out


def tame_unit_root(numer,denom,r,precision):
    mask=(1<<precision)-1;out=1
    for j in range(1,precision):
        if ((product(power_mod(out,r,mask),denom)^numer)>>j)&1:
            out |= 1<<j
    assert (product(power_mod(out,r,mask),denom)^numer)&mask==0
    return out


def main():
    series=local=0
    for b in range(3,152,2):
        for a in range(1,b,2):
            if gcd(a,b)!=1: continue
            delta=b-a;s=delta&-delta;L=s.bit_length()-1;r=delta//s;E=s//2
            # Numerator and denominator of W^r/z^(rE), in t=1/z.
            mask=(1<<E)-1
            numer=power_mod(helpers['dickson_half'](b),a,mask)
            denom=power_mod(helpers['dickson_half'](a),b,mask)
            unit=tame_unit_root(numer,denom,r,E)
            exponents={E-i for i in range(E) if unit>>i&1}
            assert exponents=={1<<k for k in range(L)}
            series+=1
    for L in range(1,11):
        if L==1:
            exp,log=[1],[-1,0]
        else:
            exp,log=helpers['field_table'](L)
        def square(y):return exp[(2*log[y])%len(exp)] if y else 0
        for m in range(1,31):
            count=0
            for x in range(1<<L):
                value=0;y=x
                for j in range(L):value^=y;y=square(y)
                y=x
                for j in range(m):y=square(y)
                if value==0 and x==y:count+=1
            g=gcd(m,L)
            assert count==(1<<g if (L//g)%2==0 else 1<<(g-1))
            assert (count==2)==(gcd(2*m,L)==2)
            local+=1
    print(f'{series} local reciprocal Laurent principal parts independently matched the additive trace polynomial; {local} trace-kernel Frobenius fixed counts verified.')


if __name__=='__main__':main()

"""Check finite examples, owner determinants and exact elementary constants in the proofs."""
from fractions import Fraction
from math import gcd,lcm
import json

def window(a,k):
    return lcm(*range(a,a+k))

def run_for(L,x):
    a=b=x
    while a>1 and L%(a-1)==0:a-=1
    while L%(b+1)==0:b+=1
    lengths={j-i+1 for i in range(a,b+1) for j in range(i,b+1) if window(i,j-i+1)==L}
    assert lengths==set(range(min(lengths),b-a+2))
    return [L,a,b,min(lengths),max(lengths)]

def factors(n):
    fac=[];p=2
    while p*p<=n:
        power=1
        while n%p==0:
            power*=p;n//=p
        if power>1:fac.append(power)
        p+=1 if p==2 else 2
    if n>1:fac.append(n)
    return fac

def main():
    c=Fraction(103883,100000);delta=Fraction(51,200)
    t=Fraction(23,77)
    assert t-t*t/2+t**3/3-t**4/4>delta
    assert delta/25>Fraction(1,100) and 1/Fraction(50)>Fraction(1,100)
    assert 2*c/100<Fraction(1,10) and Fraction(475,1000)/(2*c)>Fraction(1,100)
    assert 2*Fraction(77,100)>1+Fraction(525,1000) and Fraction(25,13)-Fraction(1,100)>Fraction(19,10)
    power_exponents = [(2+7*Fraction(1,2))/12, Fraction(5,6)/2,
                       (3+2*Fraction(1,2))/9,(3-Fraction(9,20))/6]
    assert power_exponents==[Fraction(11,24),Fraction(5,12),Fraction(4,9),Fraction(17,40)]
    assert max(power_exponents)==Fraction(11,24)>Fraction(9,20)
    for K in (1000,1001):
        e=Fraction(4,13*(K-4))
        assert 8/e*(Fraction(1,26)+e/2)==K
    runs=[run_for(L,a) for L,a in [(210,5),(210,14),(420,4),(420,20),(1980,9),(1980,44)]]
    assert all(x[4]<y[3] or y[4]<x[3] for x,y in zip(runs[::2],runs[1::2]))
    m0=10000036;row=[factors(m0+i) for i in range(1,6)]
    assert [max(v) for v in row]==[743,1879,2377,2809,839]
    assert max(max(v) for v in row)**2<4*m0
    sub=[window(a,5) for a in range(14,18)]
    assert window(14,6)==window(16,6)==1627920 and 1627920 not in sub
    checks=0;large=0
    for k in range(2,7):
        for n in range(36):
            for m in range(n+k,76):
                edges=[(A,B,gcd(A,B)) for A in range(n+1,n+k+1) for B in range(m+1,m+k+1)]
                cap=(k-1)*(m+n+2*k)
                for j,(A,B,q) in enumerate(edges):
                    for C,D,w in edges[:j]:
                        det=B*C-D*A
                        assert abs(det)<=cap and det%(q*w)==0
                        if q*w>cap:
                            assert not det and gcd(B//q,D//w)>1
                            large+=1
                        checks+=1
    print(json.dumps({'historical_divisor_runs':runs,'overlapping_six_term_lcm':1627920,
       'dyadic_discrepancy_exponents':[str(x) for x in power_exponents], 'five_term_subinterval_lcms':sub,'later_start_without_two_large_divisors':m0,
       'prime_power_factorizations':row,'checked_owner_pairs':checks,'over_threshold_pairs':large},indent=2))

if __name__=='__main__':
    main()

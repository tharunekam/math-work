"""Independent exact integer controls for odd-cycle rectangle identities."""
from itertools import product
from fractions import Fraction as F
import json
def identity():
    count=0
    for den in range(1,13):
        for j in range((den+1)//2,den+1):
            p=F(j,den);t=2*p-1
            for ia,ib in product(range(-8,9),repeat=2):
                a,b=F(ia,8),F(ib,8);x,y=(1+a)/2,(1+b)/2
                L=max(F(0),x*(y+p-1),y*(x+p-1),p*(x+y-1))
                first=p*abs(a+b);second=t+(1-p)*abs(a-b)+a*b
                assert 4*L-2*p*(x+y-1)==max(first,second)
                B,C=max(abs(a),abs(b)),min(abs(a),abs(b))
                sign=(a*b>0)-(a*b<0)
                assert second-first==(1-B)*(t-sign*C)
                assert 2*sign*C==abs(a+b)-abs(a-b)
                count+=1
    return count
def cycles():
    count=0
    for n in [3,5,7,9]:
        for a in product([-1,0,1],repeat=n):
            if sum(a):continue
            pairs=list(zip(a,a[1:]+a[:1]));h=max(map(abs,a))
            assert sum(abs(x+y)for x,y in pairs)>=2*h
            assert sum(abs(x-y)for x,y in pairs)>=2*h
            count+=1
        p=F(n,2*(n-1));assert n*(2*p-1)==2*p
        full={0,*range(3,n-1,2)}
        assert len(full)==(n-1)//2 and all((i+1)%n not in full for i in full)
        assert 1 not in full and 0 in full and 2 not in full
    return count
print(json.dumps({'edge_chamber_controls':identity(),'zero_sum_odd_cycle_controls':cycles(),
 'odd_cycle_lengths_checked':[3,5,7,9],'pentagon_transition':'5/8',
 'general_transition':'n/(2(n-1))'},indent=2))

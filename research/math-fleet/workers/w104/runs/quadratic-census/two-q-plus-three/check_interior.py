"""Independent verification of identities in the coprime inner-gap argument."""
from math import gcd
from pathlib import Path
import json
from check import field

def verify(m):
    q,mod,mul,sq,tr,exp,log=field(m)
    def power(x,t):
        return exp[log[x]*t%(q-1)] if x else 0
    def div(x,y):
        assert y
        return mul(x,power(y,-1))
    rows=[]
    for k in range(1,m-1):
        if gcd(k,m)!=1:
            continue
        r=2**(m-k)
        E=pow(1-r,-1,q-1)
        def value(a):
            den=sq[a]^power(a,r)
            return power(div(sq[a]^a,den),E) if den else None
        def P(x):
            return power(x,2-r)^x
        exceptional=set()
        good=0
        for a in range(2,q):
            u=value(a)
            if u is None:
                exceptional.add(a)
                continue
            b=power(a,-1)
            c=power(a^1,-1)
            assert value(a^1)==u
            assert value(b)==div(u,a)
            assert value(c)==div(u,a^1)
            assert P(value(b))==P(value(c))==P(u)
            assert power(u,-1)^power(value(b),-1)^power(value(c),-1)==0
            good+=1
        assert len(exceptional)==(2**gcd(k+1,m))-2
        s=0
        for x in range(1,q):
            if tr[x]:
                s^=div(P(x),x)
        assert s==0
        result=dict(k=k,valid_parameters=good,exceptional=len(exceptional),trace_power_sum=s)
        if not m%2 and gcd(k+1,m)==2:
            pair_sum=0
            for u in exceptional:
                pair_sum ^= div(P(u),u)
            assert pair_sum==1
            result['GF4_pair_sum']=pair_sum
        rows.append(result)
    return dict(m=m,polynomial=hex(mod),rows=rows)
if __name__=='__main__':
    data=[verify(m) for m in range(4,14)]
    Path(__file__).with_name('check_interior.json').write_text(json.dumps(data,indent=2)+'\n')
    print(sum(len(a['rows']) for a in data),sum(r['valid_parameters'] for a in data for r in a['rows']))

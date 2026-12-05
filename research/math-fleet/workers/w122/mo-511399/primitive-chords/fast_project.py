"""Skip big norm squares by reading the norm from the next complete quotient."""
import json,sys
from math import isqrt,prod
from itertools import product
from pathlib import Path
from sympy import sqrt_mod
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'squarepair'))
from pell_fibers import records as original,combine
import w10_follow


def fast_records(D,k,fs,limit):
    h=isqrt(D)
    if h*h==D:
        yield from original(D,k,fs,limit)
        return
    vmax=isqrt((limit*limit-k*k)//D)
    tables=[]
    for p,e in fs.items():
        table=[(1,[0])]
        for j in range(1,e+1):
            m=p**(2*j);roots=sqrt_mod(D,m,all_roots=True)
            if roots:table.append((m,list(map(int,roots))))
        tables.append(table)
    for terms in product(*tables):
        m=1;starts=[0]
        for part,roots in terms:
            starts=[combine(s,m,t,part) for s in starts for t in roots];m*=part
        g=k//isqrt(m);qmax=vmax//g
        for z in starts:
            P,Q=-z,m;sign=1
            prev_p,p,prev_q,q=0,1,1,0
            while True:
                t=(P+h+int(Q<0))//Q
                prev_q,q=q,t*q+prev_q
                if q>qmax:break
                prev_p,p=p,t*p+prev_p
                P=t*Q-P;Q=(D-P*P)//Q;sign=-sign
                if Q==sign:
                    u=m*p+z*q
                    if u>0 and u*g<=limit:
                        assert u*u-D*q*q==m
                        yield g*u,g*q


def compare():
    from sympy import factorint
    for d in range(1,56):
        for k in range(1,34):
            fs=factorint(k)
            assert sorted(original(d,k,fs,10**11))==sorted(fast_records(d,k,fs,10**11)),(d,k)
    print('1815 independent complete norm streams agreed')

if __name__=='__main__':
    if sys.argv[1]=='test':compare()
    else:
        w10_follow.records=fast_records
        abcs=list(map(json.loads,Path(sys.argv[1]).open()));index,exponent=map(int,sys.argv[2:])
        model,hits=abcs[index];r=w10_follow.search(model,10**exponent,1000000)
        assert r['status']=='completed' and set(hits)<=dict(r['marks']).keys()
        print(json.dumps(r,separators=(',',':')))

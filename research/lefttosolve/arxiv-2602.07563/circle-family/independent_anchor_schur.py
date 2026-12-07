"""Verify both root counts without bivariate extraction, Routh or complex roots.

At a specific integer board use the natural normalized factors 1-a*u,
update all live numerators to a common denominator after each pivot, and
run integer Schur reduction on the resulting univariate polynomial.
"""
from fractions import Fraction as F
from functools import reduce
from math import gcd,lcm
from pathlib import Path
import hashlib,json
here=Path(__file__).resolve().parent
def primitive(p):
    den=lcm(*(F(x).denominator for x in p))
    q=[int(x*den) for x in p]
    g=reduce(gcd,q)
    assert g
    return [v//g for v in q]
def numerator(k,m,n):
    prev={0:[F(1)]}
    for i in range(1,k+1):
        cur={}; h=n-k+i
        for j in range(i+1):
            vert=prev.get(j,[]);diag=prev.get(j-1,[]);hor=cur.get(j-1,[])
            aa=F(0) if j==i else F(1,m-j)
            bb=F(m*n,k*h)*(i-j+1)
            q=[aa*(vert[t] if t<len(vert) else 0)+(diag[t] if t<len(diag) else 0)+
               bb*(hor[t-1] if 0<t<=len(hor) else 0)
               for t in range(max(len(vert),len(diag),len(hor)+1))]
            if j<i:
                rate=F((i-j)*m*n,k*(m-j)*h)
                for tab in [prev,cur]:
                    for v,a in tab.items():
                        tab[v]=[x-rate*y for x,y in zip(a+[0],[0]+a)]
            if j: del prev[j-1]
            while q[-1]==0 and len(q)>1:q.pop()
            cur[j]=q
        prev=cur
    p=prev[k]
    assert p[0]==1 and len(p)==1+k*(k-1)//2
    return primitive(p)
def schur(p,r):
    v=primitive([a*r**j for j,a in enumerate(p)]);count=0;steps=''
    while len(v)>1:
        a,b=v[0],v[-1];assert abs(a)!=abs(b)
        # |a|>|b|: aP-bP* is a degree-reduced polynomial with
        # unchanged zero count. |a|<|b|: bP-aP* has a factor x;
        # removing it reduces the zero count by one (Rouche).
        if abs(a)>abs(b):
            w=[a*x-b*y for x,y in zip(v,reversed(v))][:-1];steps+='-'
        else:
            w=[b*x-a*y for x,y in zip(v,reversed(v))][1:];steps+='+';count+=1
        while len(w)>1 and w[-1]==0:w.pop()
        g=reduce(gcd,w);assert g;v=[x//g for x in w]
    assert v[0]!=0
    return {'interior':count,'boundary':0,'strict_schur_steps':steps}
def run():
    rows=[]
    for k in [7,8,9,10]:
        pp=next(iter(sorted(here.glob(f'RANK{k}_SHARP_COEFFICIENTS*.json'))))
        cert=json.loads(pp.read_text())
        l,h=map(F,cert['initial_isolating_bracket']);assert 1<l<h
        def ev(p,x):
            t=0
            for a in reversed(p):t=x*t+a
            return t
        values={}
        for tag,m,n in [('square',k,k),('off_square',k+1,k+1)]:
            p=numerator(k,m,n)
            values[tag]={'board':[m,n],
                  'polynomial_sha256':hashlib.sha256(' '.join(map(str,p)).encode()).hexdigest(),
                  'lower':schur(p,l),'upper':schur(p,h)}
            assert values[tag]['lower']['interior']==0
            assert values[tag]['upper']['interior']==(tag=='square')
            if tag=='square':
                assert p==cert['radius_polynomial_ascending'] and ev(p,l)>0>ev(p,h)
        rows.append({'rank':k,'lower':str(l),'upper':str(h),'boards':values})
        print('rank',k,'independent normalized recurrence and four exact Schur counts passed',flush=True)
    (here/'ANCHOR_SCHUR_7_10.json').write_text(json.dumps(rows,indent=2)+'\n')
if __name__=='__main__':run()

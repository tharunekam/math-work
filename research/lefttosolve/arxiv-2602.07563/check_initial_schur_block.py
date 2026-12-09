"""Exact finite checks independent of the asymptotic analytic estimates."""
from fractions import Fraction as F
from pathlib import Path
from math import prod
import hashlib,json,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(next(d for d in (here/'circle-family',here.parent/'wastlund-circle-family') if (d/'independent_anchor_schur.py').is_file())))
from independent_anchor_schur import numerator
def tr(a):return list(map(list,zip(*a)))
def mul(a,b):return [[sum(u*v for u,v in zip(row,col)) for col in zip(*b)] for row in a]
def minus(a,b):return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]
def toe(a,d):return [[a[j-i] if j>=i else 0 for j in range(d)] for i in range(d)]
def run():
    small=[];checks=[]
    for k in range(4,12):
        d=prod(F(k*(k-i-j-1),(k-i)*(k-j)) for i in range(k-1) for j in range(k-1-i))
        s=k*sum(F(k+1-v,v) for v in range(1,k+1))
        assert d*s/(1-d*d)<=F(99,104)
        small.append({'k':k,'delta_square':str(d),'upper':str(d*s/(1-d*d))})
    for k in range(3,11):
        for m,n in [(k,k),(k+1,k),(k,k+4),(2*k+1,15*k+2)]:
            p=numerator(k,m,n);a=[F(v,p[0]) for v in p];b=a[::-1]
            assert 0<abs(a[-2]-a[-1]*a[1])/(1-a[-1]**2)<1
            for d in sorted({2,min(len(p)-1,3),min(len(p)-1,6)}):
                u,v=toe(a,d),toe(b,d); q=[]
                for j in range(d):q.append(b[j]-sum(a[i]*q[j-i] for i in range(1,j+1)))
                qt=toe(q,d);identity=[[int(i==j) for j in range(d)] for i in range(d)]
                assert mul(qt,u)==v
                G=minus(mul(tr(u),u),mul(tr(v),v))
                assert G==mul(mul(tr(u),minus(identity,mul(tr(qt),qt))),u)
                checks.append({'k':k,'m':m,'n':n,'order':d,'gram_sha256':hashlib.sha256(repr(G).encode()).hexdigest()})
    (here/'INITIAL_SCHUR_BLOCK_CHECK.json').write_text(json.dumps(dict(small=small,factorizations=checks),indent=2)+'\n')
    print(len(small),'finite rational bounds;',len(checks),'exact Gram factorizations')
if __name__=='__main__':run()

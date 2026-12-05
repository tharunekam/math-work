"""Exact outside-S origins and scalar progressions on small-conductor split curves."""
from fractions import Fraction as Q
from pathlib import Path
from math import gcd,isqrt,prod
from itertools import combinations
from collections import Counter
from hashlib import sha256
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from search import blocks,cubic,evaluate,fiber,root

def add(f,P,R):
    x,y=P;z,w=R
    if x==z:
        if y==-w:return None
        assert y==w
        s=(3*x*x+2*f[2]*x+f[1])/(2*y)
    else:s=(y-w)/(x-z)
    a=s*s-f[2]-x-z;b=s*(x-a)-y
    assert b*b==evaluate(f,a)
    return a,b

def isprime(n):
    return n>=2 and all(n%k for k in range(2,isqrt(n)+1))
def sq(v):s=isqrt(v);return s*s==v
def make(file):
    st=Counter();amap={}
    for label,ai,pts,_ in blocks(file):
        rs=sorted(x for x,y in pts.items() if not y)
        if len(rs)!=3:continue
        st['split']+=1;f=cubic(ai);pv=[(x,y) for x,y in pts.items() if y];extra=set()
        for i,P in enumerate(pv):
            for j in range(i,len(pv)):
                R=pv[j]
                for eps in ([1] if i==j else [1,-1]):
                    V=add(f,P,(R[0],eps*R[1]));st['chords']+=1
                    if V:extra.add(V[0])
        coords=set(pts)|extra
        for o in sorted(extra):
            if o<=max(rs):continue
            d=o.denominator;q=isqrt(d)
            assert d==q*q
            if q<=71 or q>1000 or not isprime(q):continue
            A,marks=fiber(rs,o,coords);assert gcd(A[1]-A[0],A[2]-A[0])%(q*q)==0
            row=dict(label=label,ainvs=ai,roots=list(map(str,rs)),O=str(o),p=q,A=A,marksInChordPool=marks)
            if A in amap:assert amap[A]['label']==label and amap[A]['O']==str(o)
            amap[A]=row
    rows=sorted(amap.values(),key=lambda v:(v['A'][-1],v['A']))
    return st,rows

def main():
    f=Path(__file__).resolve().parents[1]/'bounded-input.tmp';st,rows=make(f)
    # All normalized triples tested on x=1..65536. Density-correct residue sieves;
    # square tests are authoritative and each witnessed ordinate is checked again.
    limit=65536;mods=[64,63,55,13];hist=Counter();hit=[];nt=0
    for v in rows:
        A=v['A'];rs=[set(x for x in range(m) if prod(1+a*x for a in A)%m in {k*k%m for k in range(m)}) for m in mods]
        xs=[]
        for x in range(1,limit+1):
            if any(x%m not in z for m,z in zip(mods,rs)):continue
            n=prod(1+a*x for a in A);nt+=1
            if sq(n):xs.append(x)
        assert set(x for x in v['marksInChordPool'] if x<=limit)<=set(xs)
        if xs:v['boundedMarks']=xs;hit.append(v)
        hist[len(xs)]+=1
    print(json.dumps(dict(inputSha256=sha256(f.read_bytes()).hexdigest(),stage='all sums/differences of all published non-two-torsion finite ordinate representatives on each split source; selects prime X denominator p^2 for 71<p<=1000',stats=st,normalizedModels=len(rows),xBound=limit,integerSquareTests=nt,markHistogram=hist,minimumHeightModels=rows[:10],allPositiveHits=hit,maxChordPoolMarks=max([len(v['marksInChordPool']) for v in rows] or [0]),nonemptyChordPool=[v for v in rows if v['marksInChordPool']]),separators=(',',':')))
if __name__=='__main__':main()

from fractions import Fraction as F
from math import isqrt
from itertools import combinations,product
from pathlib import Path
from affine_sections import square
import json
HERE=Path(__file__).resolve().parent
def candidates(K,m):
    x=[sum(K)-K[i] for i in m];h=[K[i]-K[i]*K[i]/v for i,v in zip(m,x)]
    D=x[0]*x[1]
    if square(D) or h[0]==h[1]:return []
    def W(d):return D*(d-h[0])*(d-h[1])
    pts=[]
    for a,b in combinations(K,2):
        if a+b==0:return []
        d=a*b/(a+b);v=W(d)
        if not square(v):return []
        w=F(isqrt(v.numerator),isqrt(v.denominator))
        pts.append((d,w,a+b))
    out=[]
    for signs in product(*[[-1,1] if q else [1] for _,q,_ in pts]):
        (s,S,xs),(t,T,xt),(u,U,xu)=[(d,q*sig,x) for (d,q,x),sig in zip(pts,signs)]
        det=(t-s)*(U-S)-(u-s)*(T-S)
        assert det
        p=((xt-xs)*(U-S)-(xu-xs)*(T-S))/det
        r=((t-s)*(xu-xs)-(u-s)*(xt-xs))/det
        if not r:continue
        q=xs-p*s-r*S
        # Norm a necessary test from three exact square products at rational d's.
        checks=[]
        for d in range(1,40):
            w2=W(d)
            val=F(1)
            for k in K:
                base=k*k+(d-k)*(p*d+q)
                val*=base**2-(d-k)**2*r*r*w2
            checks.append(square(val))
        out.append(dict(p=str(p),q=str(q),r=str(r),allNormSquares=all(checks)))
    return out
def main():
    old=HERE.parents[1]/'mo511399'/'three-pair-sums'
    labels=set()
    for z in json.loads((old/'seed-models.json').read_text()):
        for M,d,K,mask in z['sources']:labels.add((tuple(F(k,M) for k in K),tuple(i for i in range(3) if mask&(1<<i))))
    labels.add(((F(3),F(67),F(84)),(1,2)))
    total=0;geometric=0;results=[]
    for K,m in sorted(labels):
        rows=candidates(K,m)
        geometric+=int(bool(rows));total+=len(rows)
        if rows:results.append(dict(K=list(map(str,K)),m=m,rows=rows))
    print(json.dumps(dict(presentations=len(labels),rationalTrianglePresentations=geometric,triangleCandidates=total,cases=results),indent=2))
if __name__=='__main__':main()

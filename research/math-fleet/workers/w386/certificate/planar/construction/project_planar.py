"""Check all generic projection orders of a finite integer point configuration."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json
from planar import enumerate_sets,desired

here=Path(__file__).resolve().parent
T=list(combinations(range(15),3))
cases={(k,d):desired(k,d) for k in (1,2,3) for d in range(16)}
def proper(x,y):
    def area(a,b,c):return (x[b]-x[a])*(y[c]-y[a])-(x[c]-x[a])*(y[b]-y[a])
    vals=[area(*t) for t in T]
    if not all(vals):return
    up={t:v>0 for t,v in zip(T,vals,strict=True)}
    neg5=False
    for s in range(15):
        u={};v={}
        for t in range(s+1,15):
            u[s,t]=v[s,t]=2
            for a in range(s+1,t):
                u[a,t]=max((u[k,a]+1 for k in range(s,a) if u[k,a] and up[k,a,t]),default=0)
                v[a,t]=max((v[k,a]+1 for k in range(s,a) if v[k,a] and not up[k,a,t]),default=0)
            cup=max(u[a,t] for a in range(s,t));cap=max(v[a,t] for a in range(s,t))
            if cup>=5 or cap>=6 or (cup>=4 and cap>=4) or (cup>=3 and cap>=5):return
            neg5 |= cap==5
    if neg5:return min(abs(v) for v in vals)

def witnesses(x,y,missing):
    # Project to X=p*x+q*y, with q positive. Between consecutive slopes
    # of ties, every point order is constant. Horizontal projections occur
    # in the two exterior intervals as well.
    breaks=sorted(set(Fraction(y[a]-y[b],x[b]-x[a]) for a,b in combinations(range(15),2) if x[b]!=x[a]))
    interior=[Fraction(l.numerator+r.numerator,l.denominator+r.denominator) for l,r in zip(breaks,breaks[1:])]
    for f in [breaks[0]-1]+interior+[breaks[-1]+1]:
        P=f.numerator;Q=f.denominator
        X=[P*a+Q*b for a,b in zip(x,y)];Y=[-v for v in x]
        order=sorted(range(15),key=X.__getitem__)
        for flip in (False,True):
            a=[X[i] for i in order];b=[Y[i] for i in order]
            if flip:a=[-z for z in reversed(a)];b=b[::-1]
            for t in (1,-1):
                c=[z*t for z in b]
                def positive(i):return (a[i+1]-a[i])*(c[i+2]-c[i])>(c[i+1]-c[i])*(a[i+2]-a[i])
                match=[p for p in missing if all(positive(i)==sign for i,sign in cases[p])]
                if not match:continue
                area=proper(a,c)
                if area:
                    for p in match:yield p,{'x':a,'y':c,'min_area':area}

def main():
    separated=json.loads((here/'separated-planar.json').read_text())
    found={k:{'x':list(range(15)),'y':ys,'min_area':proper(list(range(15)),ys)} for k,ys in separated.items()}
    missing={p for p in cases if f'{p[0]}-{p[1]}' not in found}
    for y in enumerate_sets().values():
        for p,coords in witnesses(list(range(15)),y,missing):
            missing.discard(p);found[f'{p[0]}-{p[1]}']=coords
        if not missing:break
    print("missing",sorted(missing))
    (here.parent/'points.json').write_text(json.dumps(found,indent=2)+'\n')
if __name__=='__main__':main()

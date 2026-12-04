"""Bounded coefficient-class scans with explicit per-class coverage, useful for large b."""
import json,sys
from itertools import combinations
from math import gcd,isqrt,prod
from functools import cache
from pathlib import Path
from sympy import factorint
from cf_pell import bounded
from fixed_pell import squares

mods=(16,9,25,49,11,13,17,19,23,29,31,37,41,43)
@cache
def local(aa,bb,cc,kk,m):
    q={s*kk%m for s in squares(m)}
    return any((cc*x+1)%m in q and (aa*x+1)*(bb*x+1)%m in q for x in range(m))

@cache
def factors(n):return tuple(int(v) for v in factorint(n))

def scan(a,b,c,xs,xmax,work):
    ps=sorted(set(factors(c-a))|set(factors(c-b)))
    ks=[1]
    for p in ps:
        if gcd(p,c)==1:ks += [k*p for k in ks]
    N=(b-a)**2;umax=2*a*b*xmax+a+b
    classes=[];budget=0;ans=set();blocked=0
    for k in sorted(ks,reverse=True):
        if not all(local(a%m,b%m,c%m,k%m,m) for m in mods):continue
        d=a*b*k;h=isqrt(d);cost=1 if h*h==d else 1+N//(2*h)
        if work is not None and budget+cost>work:
            blocked+=1;continue
        budget+=cost;points=bounded(d,N,umax);new=set()
        for U,V in points:
            if U<=a+b or (U-a-b)%(2*a*b) or V%2:continue
            x=(U-a-b)//(2*a*b);v=c*x+1
            if v%k or isqrt(v//k)**2!=v//k:continue
            z=(a*x+1)*(b*x+1)*v;assert isqrt(z)**2==z
            new.add(x);ans.add(x)
        classes.append([k,cost,len(points),sorted(new)])
    return {'triple':[a,b,c],'seed_x':xs,'xmax':str(xmax),'all_k':len(ks),'scanned':len(classes),'blocked':blocked,'locally_excluded':len(ks)-len(classes)-blocked,'scan_cost':budget,'classes':classes,'all_positive_in_scanned_classes':sorted(ans),'new':sorted(ans-set(xs))}
if __name__=='__main__':
    src,out,exp,cap=sys.argv[1:5];rows=[]
    for l in open(src):
        a,b,c,k,*xs=map(int,l.split());assert len(xs)==k
        r=scan(a,b,c,xs,10**int(exp),int(cap));rows.append(r)
        if r['new']:print('HIT',r['triple'],r['new'],flush=True)
    Path(out).write_text(json.dumps(rows,separators=(',',':'))+'\n')
    print('curves',len(rows),'complete',sum(not r['blocked'] for r in rows),'scanned classes',sum(r['scanned'] for r in rows),'budget-blocked classes',sum(r['blocked'] for r in rows))

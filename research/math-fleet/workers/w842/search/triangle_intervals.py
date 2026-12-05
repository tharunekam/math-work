"""Cover eligible bounded interior pairs by constant-gap triangle intervals.

The finite coloring is Erickson.TriangleDirections from W253; the marked
necessary condition comes from @i-qedaudit. No graph experiment is used to
accept a row: one fixed choice covers an entire interval arithmetically.
"""
from pathlib import Path
from math import gcd, prod
import json

D=Path(__file__).resolve().parent
cut={3:108,5:700,7:2548,11:9196,13:16900,17:35836,19:218044,23:2223916}
primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
rad={q:prod(r for r in primes if r<=q) for q in primes}

def bounds():
    for p,bound in cut.items():
        stride=prod(q for q in primes if q<p)
        for g in range(stride,bound,stride):
            if g%p==0:continue
            lo=max(11,2*g+3)
            hi=min((g+1)**2,p*(g+1))
            if lo<=hi:yield g,p,lo,hi

def best(g,c):
    ans=None
    for q in primes[1:]:
        if g%q==0:continue
        top=(c-1)//q
        for b in range(top,0,-1):
            L=(b//3-1)//2*2+1
            end=q*b+1+L
            if L<=0 or end<c or g>=(q-1)*b or g>=2*q*L:break
            if ans and end<=ans[0]:break
            if gcd(q*b-g,rad[q])==1:
                ans=(end,q,b);break
    return ans

def compute():
    rows=[];rem=[];counts={'envelope':0,'gap_divides':0,'triangle':0,'remaining':0}
    for g,miss,lo,hi in sorted(bounds()):
        counts['envelope']+=hi-lo+1
        a=next(a for a in range(2,miss+1) if g%a)
        bound=min(hi,a*(g+1)); counts['gap_divides']+=hi-bound
        c=lo; intervals=[]; exceptions=[]
        while c<=bound:
            ans=best(g,c)
            if ans:
                end,q,b=ans; end=min(end,bound);intervals.append([c,end,q,b]);counts['triangle']+=end-c+1;c=end+1
            else:
                exceptions.append(c);rem.append([c,c-g]);counts['remaining']+=1;c+=1
        rows.append([g,miss,lo,hi,bound,intervals,exceptions]);
    (D/'triangle-intervals.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
    (D/'triangle-remaining.json').write_text(json.dumps(rem,separators=(',',':'))+'\n')
    counts.update(gaps=len(rows),intervals=sum(len(r[5]) for r in rows),max_c=max(r[3] for r in rows),max_exception=max((c for c,m in rem),default=0));print(counts)
    (D/'triangle-summary.json').write_text(json.dumps(counts,indent=2)+'\n')
if __name__=='__main__':compute()

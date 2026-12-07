"""Compare the 21 completely lift-excluded configurations with the earlier slice screen."""
import json,itertools
from pathlib import Path
from check_medium_quotients import bits,total,vec
from check_five_pencils import pts
from hyperplane_pencils import evaluate,C
ROOT=Path(__file__).resolve().parent
def check(s):
    out=[]
    for normal,c,W,p,known,*_ in evaluate(s,[]):
        def f(x):return sum(a*b for a,b in zip(vec(normal),vec(x)))%3
        R=tuple(q for q in pts(s['T'])if f(q)==c);m=len(R)
        occupied=set()
        for b in [s['AB_pair'],*s['A_triples'],*s['B_triples'],*s['B_pairs']]:occupied.update(itertools.combinations(pts(b),2))
        def free(t):return not any(p in occupied for p in itertools.combinations(t,2))
        choices=[(set(t),set(itertools.combinations(t,2)))for t in itertools.combinations(R,4)if free(t)and all(total(v)!=(0,0,0)for v in itertools.combinations(t,3))]
        cap=min(3,max((k for k in [1,2,3] if any(len(set.union(*[u for _,u in p]))==6*k for p in itertools.combinations(choices,k))),default=0))
        j=sum(f(h//27)==0 for h in C[3:]);rem=[m-sum(f(z)==c for z in pts(v))for v in s['B_pairs']]
        lo=sum(max(0,(u-(10-j)+1)//2)for u in rem)
        hi=sum(min(j+1,r//2)for r in rem)
        if not j:
            lines=[bits(t)for t in itertools.combinations(R,3)if free(t)and total(t)==(0,0,0)]
            a=[[None]+[v for v in lines if not v&q]for q in s['B_pairs']]
            hi=max(sum(z is not None for z in choice)for choice in itertools.product(*a)if len(set(z for z in choice if z is not None))==sum(z is not None for z in choice))
        if p-known<lo or (c and p-known>hi+cap):out.append([normal,c,p,known,lo,hi,cap])
    return out
if __name__=='__main__':
    seeds=json.load(open(ROOT/'medium-seeds.json'));v=[check(s)for s in seeds];print([i for i,q in enumerate(v)if q])
    (ROOT/'individual-seed-slice-crosswalk.json').write_text(json.dumps({'excluded_on_slices':[i for i,q in enumerate(v)if q],'require_further_full_lift_evidence':[i for i,q in enumerate(v)if not q],'witnesses':v},separators=(',',':'))+'\n')

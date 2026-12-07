"""Exact feasible vertex types and three integer linear certificates."""

import itertools
import json
from collections import defaultdict
from fractions import Fraction

CASES=[
    (25,-1,7,10,1,30,(1,1,0,-32,-14,6,0,1,2)),
    (25,2,4,13,1,18,(-1,0,-3,-20,-8,5,-1,0,-2)),
    (26,0,6,12,2,120,(30,0,0,-74,-23,12,0,7,0,-10)),
]

def dot(xs,ys):return sum(a*b for a,b in zip(xs,ys))

def main():
    answer=[]
    for h,e,nplus,nzero,cut,scale,multipliers in CASES:
        groups=[(1,nplus),(0,nzero)]+([(e,1)] if e else [])
        total_slack=18*383-15*(484-h)
        counts=[nplus,nzero,int(bool(e))]
        total=counts+[12,total_slack,78,7*nplus,6*nzero,6+e if e else 0]
        if h==26:total.append(15)
        value=dot(total,multipliers)
        assert value>0
        tested=0;result=defaultdict(set)
        for j,(u,n) in enumerate(groups):
            for g,s,b,x in itertools.product(range(5-u),range(total_slack+1),range(3,8),
                                              range(2 if e and j!=2 else 1)):
                local_h=h-21+g-s
                if local_h<0:continue
                p=5*b-14-u*(u+1)//2-g-local_h-e*x
                q=11-b-u-p-x
                if not 0<=p<=nplus-(j==0) or not 0<=q<=nzero-(j==1):continue
                if 2*(404-g)+97+b>909:continue
                col=[int(j==i) for i in range(3)]+[g,s,b,p,q,x]
                if h==26:col.append(p if j==0 else 0)
                wanted=(g==0 and b==4 and s<=cut)
                assert dot(col,multipliers)<=scale*int(wanted)
                tested+=1
                if not wanted:continue
                new=[]
                for i,((exponent,m),incoming) in enumerate(zip(groups,[p,q,x])):
                    new.extend([exponent-1]*incoming)
                    new.extend([exponent]*(m-(i==j)-incoming))
                new=tuple(sorted(new));assert len(new)==17 and sum(new)==-1
                assert sum(t*t for t in new)==53-2*(21+s)
                result[21+s].add(new)
        answer.append(dict(holes=h,exception=e,types=tested,cutoff=cut,
                           lower_bound=str(Fraction(value,scale)),
                           histograms={s:sorted(v) for s,v in sorted(result.items())}))
    print(json.dumps(answer,indent=2))

if __name__=='__main__':main()

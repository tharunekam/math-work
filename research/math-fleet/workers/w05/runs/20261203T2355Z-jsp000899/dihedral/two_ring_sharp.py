"""Recompute candidates whose disjoint-interval lower bound meets the target."""
from collections import Counter
import json
import math
from two_rings import chord_palette, distinct_lb, radius_candidates, shared_diameter, trig_cos

def sharp(max_order=24):
    out=[]
    for m in range(3,max_order+1):
        for n in range(3,max_order+1):
            if m+n<16:
                continue
            L=math.lcm(m,n)
            target=(m+n)//2
            if (L+1)//2>=target:
                continue
            for s in [0,1]:
                if shared_diameter(m,n,s):
                    continue
                c=[trig_cos(j,L) for j in range(s,L+1,2)]
                if len(c)>=target:
                    continue
                for typ,i,j,r in radius_candidates(m,n,s):
                    if r.b<=0 or r.a>=1:
                        continue
                    r2=r*r
                    ds=[*chord_palette(m),*(r2*b for b in chord_palette(n)),*(1+r2-2*r*x for x in c)]
                    if distinct_lb(ds)==target:
                        out.append([m,n,s,typ,i,j,str(r),target])
    return out
if __name__=='__main__':
    out=sharp()
    print(json.dumps(out,indent=2))

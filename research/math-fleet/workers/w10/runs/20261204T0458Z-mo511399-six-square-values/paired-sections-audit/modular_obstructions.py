"""Check the two obstructions by direct multiplication of three linear factors."""
from itertools import product
from collections import Counter
from math import gcd
import json
from pathlib import Path

def check(b,q,prime):
    a=1
    # Both affected cases have L=2 and epsilon=-1.
    counts=Counter()
    for m,n,t in product(range(q),repeat=3):
        if m%prime==0 and n%prime==0:continue
        counts['primitive_parameters']+=1
        u=m*n
        # After cancellation R=ab divides 4; u-t = -4(au+1)(bu+1)/[R(n-m)^2].
        if ((n-m)**2*(u-t)+(4//b)*(a*u+1)*(b*u+1))%q:continue
        counts['shared_root_equation']+=1
        polys={( (-(u+v+w))%q,(u*v+u*w+v*w)%q,(-u*v*w)%q )
               for v,w in product(range(q),repeat=2)}
        for i,H in enumerate((-m*m,-n*n)):
            # F_H=(X-t)(X+H)^2 - (4H/(ab))(aX+1)(bX+1).
            F=((-t-2*H)%q,(H*H-2*H*t-(4*H//b)*(a+b))%q,
               (-t*H*H-4*H//b)%q)
            if F not in polys:break
            counts[['first_split','both_split'][i]]+=1
    return {k:counts[k] for k in ['primitive_parameters','shared_root_equation','first_split','both_split']}

results={str((b,q)):check(b,q,p) for b,q,p in [(2,8,2),(4,3,3)]}
assert all(v['both_split']==0 for v in results.values())
Path(__file__).with_name('modular-obstructions.json').write_text(json.dumps(results,indent=2)+'\n')
print(results)

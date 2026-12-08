"""Direct finite-field line incidence enumeration: no root factorization or CRT."""
from collections import Counter
import json

def audit(p):
    zero=[(x,y) for x in range(p) for y in range(p) if (x*x+y*y)%p==0]
    assert len(zero)==2*p-1
    hist=Counter(); forced_zero=0; assignments=0; incidence=0
    for u in range(p):
        for v in range(p):
            if not (u or v):continue
            counts=[0]*p; witnesses=[]
            for x,y in zero:
                h=(x*v-y*u)%p;counts[h]+=1
                if h==0:witnesses.append((x,y))
            M=(u*u+v*v)%p
            for h,k in enumerate(counts):
                expected=p if M==0 and h==0 else 2 if M!=0 and h!=0 else 1
                assert k==expected
                assignments+=1;incidence+=k;hist[k]+=1
            if M!=0:
                assert witnesses==[(0,0)];forced_zero+=1
    return dict(p=p,zero_norm_points=len(zero),direction_offset_assignments=assignments,total_incidences=incidence,root_count_hist=dict(sorted(hist.items())),forced_zero_checks=forced_zero)
if __name__=='__main__':print(json.dumps([audit(p) for p in [5,13,17,29,101,109,113]],indent=2))

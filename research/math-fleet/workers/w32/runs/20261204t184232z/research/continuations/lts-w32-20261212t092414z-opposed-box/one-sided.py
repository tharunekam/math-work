"""Verify one-sided support and collision bounds on actual center-pin edges."""
from box import cases, box, alpha, norm, mul, conj, pmismatch
import json

def divides(pi,b):
    q=norm(pi); x,y=mul(b,conj(pi)); return x%q==y%q==0

def run():
    out=[]
    for ps,tags,M in cases():
        local=[(-2*y,2*x+1) for x,y in box(M)]
        checks=edges=packing=far_pairs=safe_edges=0
        best=0
        for t in tags:
            a=alpha(ps,t); safe=set()
            chosen=[conj(z) if (t>>j)&1 else z for j,z in enumerate(ps)]
            for s in tags:
                beta=alpha(ps,s); P=pmismatch(ps,t,s)
                mismatch=[j for j in range(len(ps)) if ((t^s)>>j)&1]
                bad=[0]*len(ps); good=0; labels=set()
                for b in local:
                    x,y=mul(beta,b); d=norm((a[0]-x,a[1]-y)); edges+=1
                    eligible=True
                    for j,z in enumerate(ps):
                        if j in mismatch:
                            val=divides(chosen[j],b); bad[j]+=val
                            assert (d%norm(z)==0)==val
                            eligible &= not val
                        else:
                            assert d%norm(z)==0
                        checks+=1
                    if eligible:
                        good+=1; labels.add(d)
                for j in mismatch:
                    p=norm(ps[j]); lhs=bad[j]*p-4*M*M-2*p
                    assert lhs<=0 or lhs*lhs<=32*M*M*p
                    if p>13*M*M: assert bad[j]==0
                    packing+=1
                assert good>=len(local)-sum(bad)
                if P>8*M*M:
                    far_pairs+=1; safe_edges+=good
                    assert len(labels)==good and not safe&labels
                    safe|=labels
            best=max(best,len(safe))
        out.append(dict(M=M,tags=tags,prime_checks=checks,center_tag_edges=edges,packing_checks=packing,far_pairs=far_pairs,safe_edges=safe_edges,best_pin_lower=best))
    return out
if __name__=='__main__':
    print(json.dumps(run(),separators=(',',':')))

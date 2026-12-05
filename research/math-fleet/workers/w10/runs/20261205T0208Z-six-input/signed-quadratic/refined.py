"""Second-slope enclosure with the signed linear term kept."""
from fractions import Fraction as Q
import json
from math import isqrt,lcm
from gap import out,roots
from functools import lru_cache
def signed(weight,sq):return sum(w*b[w<0] for w,b in zip(weight,sq)),sum(w*b[w>=0] for w,b in zip(weight,sq))
def absolute_bounds(z):return max(0,z[0],-z[1]),max(abs(z[0]),abs(z[1]))
def ceilq(a,b):return -(-a//b)
src=json.loads((out/'first-gap.json').read_text());second=json.loads((out/'second-gap.json').read_text())
fs=[json.loads(l) for l in (out.parent/'signed-interpolation/forms.jsonl').read_text().splitlines()]
blocks=[]
for i,k,j,a,B0 in second['rows']:
    f=fs[16*i+k];X=f['xs'];ww=src[16*i+k]['weights'];w=[n*(-1 if m and j>>(m-1)&1 else 1) for m,n in enumerate(ww)]
    sq=roots([1+a*x for x in X]);S0=signed([q*x for q,x in zip(w,X)],sq);S1=signed(w,sq);h0,h1=absolute_bounds(S0);t0,t1=absolute_bounds(S1)
    assert h0>0
    # Sum upward-rounded terms on the same dyadic scale.
    E=sum(ceilq(abs(q)*v[1],8*x) for q,v,x in zip(w,sq,X))
    # |S0|*b² <= |S1|*b+E, with stronger if both S terms have the same sign.
    B=min(B0,(t1+isqrt(t1*t1+4*h0*E))//(2*h0))
    lo=a+1
    if S0[0]*S1[0]>0 and h0*t0: B=min(B,isqrt(E//h0))
    elif t0:
        # For opposite signs |S0|*b² >= |S1|*b/2-E.
        # Use b>=a+1 in S0*b >= |S1|/2-E/b.
        lo=max(lo,ceilq(t0*lo-2*E,2*h1*lo))
    if lo<=B:blocks.append([i,k,j,a,lo,B])
print(len(blocks),sum(r[-1]-r[-2]+1 for r in blocks),max(r[-1] for r in blocks))
(out/'refined.json').write_text(json.dumps(blocks,separators=(',',':'))+'\n')

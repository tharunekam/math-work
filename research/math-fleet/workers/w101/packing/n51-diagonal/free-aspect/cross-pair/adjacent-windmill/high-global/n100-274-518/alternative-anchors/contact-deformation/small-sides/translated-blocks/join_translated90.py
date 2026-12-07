"""Test a prescribed middle inventory against the pinned physical square atlas."""
from pathlib import Path
from hashlib import sha256
from math import isqrt
from functools import cache
import json

root=Path(__file__).resolve().parent
atlas=root.parent/'w101-pattern/contact-external-16/augmented.delta'
data=atlas.read_bytes()
assert sha256(data).hexdigest()=='1206e2bdc379a55cac9dd161f5d3d41b45e2d67ce53869c643c8047a508149c2'
forced=0xffffff8
eligible=[]
nread=value=shift=mask=maximum=0
for b in data:
    value|=(b&127)<<shift
    if b&128:
        shift+=7
        continue
    assert value>0
    mask+=value
    if not mask&forced:eligible.append(mask)
    value=shift=0
    maximum=max(maximum,mask.bit_length())
    nread+=1
assert not shift and nread==1012645
def ids(m):
    while m:
        b=m&-m
        yield b.bit_length()
        m ^= b
def area(m):return sum(k*(k+1) for k in ids(m))
cost={m:area(m) for m in eligible}
by={k:[m for m in eligible if m & (1<<(k-1))] for k in range(1,maximum+1)}
states=0
@cache
def cover(pool):
    global states
    states+=1
    if not pool:return ()
    choices=None
    for k in ids(pool):
        opts=[m for m in by[k] if m&pool==m]
        if not opts:return None
        if choices is None or len(choices)>len(opts):choices=opts
    for m in choices:
        solution=cover(pool^m)
        if solution is not None:return (m,)+solution
    return None
joins=[]
tails=[]
summary=[]
for N in range(28,maximum+1):
    p=((1<<N)-1)^forced
    eligible_here=[m for m in eligible if m&p==m]
    start=states
    found=cover(p)
    if found is not None:joins.append([N,[hex(m)[2:] for m in found]])
    total=area(p)
    for m in [0]+eligible_here:
        if m==p:continue
        rem=p^m
        side=isqrt(total-cost.get(m,0))
        if side*side==total-cost.get(m,0) and rem.bit_length()+1<=side:
            tails.append({'N':N,'square':hex(m)[2:],'residual':hex(rem)[2:],'side':side})
    summary.append([N,len(eligible_here),states-start])
print(nread,maximum,len(eligible),states,len(joins),len(tails),flush=True)
out={'forced':'ffffff8','labels':list(range(4,29)),'area':8100,'geometry':'A complete non-guillotine 90-square on the forced inventory remains hypothetical.','atlasSHA256':sha256(data).hexdigest(),'physicalMasksRead':nread,'maxPhysicalLabel':maximum,'eligiblePhysicalMasks':len(eligible),'exactCoverStates':states,'prefixes':summary,'completeConditionalCovers':joins,'oneFurtherUnknownSquareAfterZeroOrOnePhysicalBoard':tails}
(root/'translated90-catalogue-joins.json').write_text(json.dumps(out,indent=2)+'\n')

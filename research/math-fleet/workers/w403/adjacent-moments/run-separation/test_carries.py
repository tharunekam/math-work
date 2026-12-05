"""Check mask/carry and quadratic identities independently of the Lean list implementation."""
from collections import Counter
from itertools import product
from math import prod
import json

def runs(bits):
    out=[]
    for x in bits:
        if out and x==out[-1][-1]+1:out[-1].append(x)
        else:out.append([x])
    return out

def e2(xs):
    return (sum(xs)**2-sum(x*x for x in xs))//2

def verify(positions):
    t=runs(positions)
    if len(positions)<5 or any(len(a)<2 for a in t):return 'other'
    close=[b[0] for a,b in zip(t,t[1:]) if b[0]==a[-1]+2]
    g=len(close)
    if g>3:return 'other'
    mask=sum(1<<i for i in positions); p=mask*3
    P=[i for i in range(p.bit_length()) if p>>i&1]
    m=len(positions)
    assert len(P)==m-g and sum(P)-sum(positions)==m-sum(i-1 for i in close)
    if g==3 and len(t[0])==2:
        wT=[1<<i for i in positions]; wP=[1<<i for i in P]
        diff=12*e2(wT)-2*e2(wP)
        assert diff%16==8
        R=positions[-1]+1
        assert m+3-R-sum(u-1 for u in close)<=0
        return 'three_exact_quadratic'
    return str(g)

def mask_to_bits(mask):
    while mask:
        v=mask&-mask;yield v.bit_length()-1;mask-=v
if __name__=='__main__':
    count=Counter();wide=Counter();max_card=0
    for mask in range(1,1<<19,2):
        count[verify(list(mask_to_bits(mask)))]+=1
    for lengths in product([2,3,5,41,101,307],repeat=4):
        for gaps in [(1,1,1),(1,2,1),(3,1,1),(1,2,3),(3,3,3)]:
            start=0;xs=[]
            for j,num in enumerate(lengths):
                xs.extend(range(start,start+num))
                if j<3:start+=num+gaps[j]
            max_card=max(max_card,len(xs));wide[verify(xs)]+=1
    print(json.dumps({'all_odd_masks_below_2^19':dict(sorted(count.items())),
        'four_run_long_families':dict(sorted(wide.items())),'max_tested_cardinality':max_card},sort_keys=True,indent=2))

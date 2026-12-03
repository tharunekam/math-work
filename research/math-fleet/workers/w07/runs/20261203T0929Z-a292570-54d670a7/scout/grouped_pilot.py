"""Replay twelve recorded splits with grouped rectangles and an independent row check."""
from collections import defaultdict
from math import factorial
from itertools import permutations
from pathlib import Path
import json

root=Path(__file__).resolve().parent
packs=json.loads((root/'cover-templates.json').read_text())
splits=json.loads((root/'split-pilot.json').read_text())['splits']
orders=list(permutations(range(5)))
# For a fixed order at starting carry 0, five free output bits determine
# the complete 10-bit transition profile of that order.
profiles_by_order=[]
accept=[0]*1024
for row,order in enumerate(orders):
    ids=[]
    for carries in range(32):
        ci=co=c=0
        for j,d in enumerate(order):
            ci |= c<<d;c=(carries>>j)&1;co |= c<<d
        idx=ci+32*co
        ids.append(idx);accept[idx] |= 1<<row
    assert len(set(ids))==32
    profiles_by_order.append(ids)
last_mask=[sum(1<<j for j,p in enumerate(orders) if (allowed>>p[-1])&1) for allowed in range(32)]

def decode(code):
    f,ci=divmod(code,1024);rem=list(range(10));co=0;lead=0;outmask=0;b0=[];output=[]
    for a in range(10):
        t,f=divmod(f,factorial(9-a));b=rem.pop(t);c,z=divmod(a+b+((ci>>a)&1),10)
        co |= c<<a;outmask |=1<<z;b0.append(b);output.append(z)
    f=co.bit_count()-ci.bit_count()
    assert f in (0,1) and (outmask | (2 if f else 0))==1023
    for a in range(1,10):
        if b0[a]!=0 and (f or output[a]!=0):lead |=1<<a
    return ci,co,f,lead
def proj(bits,labels):
    return sum(((bits>>a)&1)<<j for j,a in enumerate(labels))
def spread(p):
    for g in (64,32,16,8,4,2,1):
        mask=((1<<g)-1)*(((1<<16384)-1)//((1<<(128*g))-1))
        p=(p | (p<<(127*g)))&mask
    return p
templates=[decode(code) for code in packs]
spreads=[spread(p) for p in accept]
totals=[]
for old in splits:
    lo=old['low'];hi=sorted(set(range(10))-set(lo))
    lbits=sum(1<<d for d in lo); buckets=defaultdict(int)
    for ci,co,end,lead in templates:
        delta=(co&lbits).bit_count()-(ci&lbits).bit_count()
        if delta not in (0,1):continue
        p=proj(ci,lo)+32*proj(co,lo)
        if not accept[p]:continue
        c=31 if delta else 0
        q=(proj(ci,hi)^c)+32*(proj(co,hi)^c)
        mask=accept[q]&last_mask[proj(lead,hi)]
        if mask:buckets[p]|=mask
    area=0
    for p,q in buckets.items():area |= spreads[p]*q
    count=0
    for i,ps in enumerate(profiles_by_order):
        q=0
        for p in ps:q |= buckets.get(p,0)
        assert ((area>>(128*i)) & ((1<<128)-1)) == q
        count+=q.bit_count()
    assert count==old['covered']
    totals.append({'low':lo,'distinct_nonempty_buckets':len(buckets),'covered':count})
answer={'splits':totals,'templates':len(packs),'original_rectangles':sum(s['nonempty_rectangles'] for s in splits),
        'grouped_rectangles':sum(s['distinct_nonempty_buckets'] for s in totals),
        'covered':sum(s['covered'] for s in totals),'global_distinct_carry_profiles':len({(a,b) for a,b,_,_ in templates})}
print(json.dumps(answer,indent=1))

"""All-width lower bound with both integral and half-integral midpoints."""
from collections import defaultdict
from itertools import product
from math import lcm
from pathlib import Path
import importlib.util
import json
import sys
import time
folder=Path(__file__).resolve().parents[1]
s=importlib.util.spec_from_file_location('motifs',folder/'template/check_obstruction.py')
motifs=importlib.util.module_from_spec(s);s.loader.exec_module(motifs)

def odd_tiles(k):
    D=lcm(*range(1,k+1,2));rs=list(range(1,k+1,2));split=len(rs)//2
    a,b=rs[:split],rs[split:];left=defaultdict(list)
    for row in product((-1,0,1),repeat=len(a)):
        left[sum(v*(D//d) for d,v in zip(a,row))].append(tuple(v*d for v,d in zip(row,a) if v))
    odd=set()
    for row in product((-1,0,1),repeat=len(b)):
        h=-sum(v*(D//d) for d,v in zip(b,row))
        if h not in left:continue
        e=tuple(v*d for v,d in zip(row,b) if v)
        for f in left[h]:
            t=f+e
            if not t:continue
            mx=max(map(abs,t));mask=0
            for d in t:
                # Endpoint offsets are (mx±d)/2; two slots per offset.
                mask |= 1 << (mx+d)
                mask |= 1 << (mx-d+1)
            odd.add(mask)
    return odd

def exhaust(bound,limit=2500000,budget=30):
    start=time.monotonic()
    odd=odd_tiles(bound);evens=motifs.signed_motifs(bound//2)
    tiles=sorted(odd|evens);top=max(t.bit_length() for t in tiles)
    by_bit=[sum(1<<i for i,t in enumerate(tiles) if (t>>b)&1) for b in range(top)]
    masks=[]
    for base in range(0,top,8):
        lut=[0]*256
        for j in range(1,256):
            b=base+(j&-j).bit_length()-1
            lut[j]=lut[j&(j-1)] | (by_bit[b] if b<top else 0)
        masks.append(lut)
    seen={9};front={9};total=0
    def result(status):
        return dict(jump_bound=bound,odd_masks=len(odd),even_masks=len(evens),states=len(seen),expanded=total,status=status,seconds=round(time.monotonic()-start,3))
    while front:
        new=set()
        for mask in front:
            total+=1
            if total%4096==0 and (len(seen)>limit or time.monotonic()-start>budget):return result('UNKNOWN')
            eligible=by_bit[1 if mask&1 else 0]
            v=mask
            for lut in masks:
                eligible &= ~lut[v&255];v>>=8
                if not v or not eligible:break
            while eligible:
                bit=eligible & -eligible;eligible-=bit
                u=mask|tiles[bit.bit_length()-1]
                while u&3==3:u>>=2
                if u in (6,9):return result('degree-terminal')
                if u not in seen:seen.add(u);new.add(u)
        front=new
    return result('no-terminal')

for arg in sys.argv[1:]:
    print(json.dumps(exhaust(int(arg))),flush=True)

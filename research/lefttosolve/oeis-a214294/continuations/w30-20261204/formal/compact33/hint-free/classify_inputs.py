"""Check the geometric and regional interpretation of every retained p00 input."""
import collections
import itertools
import json
from pathlib import Path
from measure import decode, digest, read_artifact
import sys

N=33
START=3845
def shape(t):
    r,c,a,b=t
    return {(r+i)*N+c+j for i,j in itertools.product(range(3),repeat=2) if i==2*a or j==2*b}
def hv(r,c):
    return START+N*r+c
def maskcheck(holes,bycell):
    nodes=0
    def go(rem,occupied):
        nonlocal nodes
        nodes+=1
        if nodes>2000000:
            raise ValueError("mask search budget exceeded")
        if not rem:
            return True
        options=None
        scan=rem
        while scan:
            bit=scan&-scan
            scan^=bit
            valid=[s for s in bycell[bit.bit_length()-1] if not s&occupied]
            if not valid:return False
            if options is None or len(valid)<len(options):options=valid
        return any(go(rem&~s,occupied|s) for s in options)
    return not go(sum(1<<p for p in holes),0),nodes
def main():
    base,_=read_artifact(Path(sys.argv[1]));data=Path(sys.argv[2]).read_bytes();ids,_=decode(data)
    orig=tuple(itertools.product(range(31),range(31),range(2),range(2)))
    tiles=[set()]+[shape(t) for t in orig]
    covers=[[] for _ in range(1089)]
    bycell=[[] for _ in range(1089)]
    for i,pts in enumerate(tiles[1:],1):
        assert len(pts)==5
        bits=sum(1<<p for p in pts)
        for p in pts: covers[p].append(i);bycell[p].append(bits)
    counters={};high=4933
    for gr,((rs,cs),cap) in enumerate(zip(itertools.product((0,17),repeat=2),(2,5,5,2))):
        for k in range(256):
            v=hv(rs+k//16,cs+k%16)
            row=high+1+k*cap
            counters[frozenset((-v,row))]='counter_seed'
            if k:
                for j in range(cap):counters[frozenset((-(row-cap+j),row+j))]='counter_carry'
                for j in range(cap-1):counters[frozenset((-v,-(row-cap+j),row+j+1))]='counter_step'
                counters[frozenset((-v,-(row-1)))]='counter_overflow'
        high+=256*cap
    assert high==8517
    fixed={hv(2,3),hv(3,0),hv(30,29),hv(29,32)}
    stats=collections.Counter(); masks=[]
    for i in ids:
        c=base[i-1];x=set(c);assert len(c)==len(x)
        if any(abs(v)>4933 for v in c):
            tag=counters[frozenset(c)]
        elif len(c)==1:
            l=c[0];p=abs(l)-START;assert 0<=p<1089;r,col=divmod(p,33)
            if r==16 or col==16:assert l<0;tag='cross_hole_free'
            else:
                assert (r<16 and col<16) or (r>16 and col>16)
                assert (l>0) == (abs(l) in fixed);tag='fixed_NW_SE'
        elif all(v<0 for v in c):
            assert len(c)==2
            a,b=sorted(-v for v in c)
            if b<=3844:assert tiles[a]&tiles[b];tag='tile_conflict'
            else:assert b-START in tiles[a];tag='tile_hole'
        elif all(START<=v<=4933 for v in c):
            p=[v-START for v in c];ok,nodes=maskcheck(p,bycell)
            assert ok,(i,p)
            masks.append(dict(original_id=i,cells=len(p),search_nodes=nodes));tag='local_hole_cut'
        else:
            hole,=[v for v in c if v>=START];p=hole-START
            assert x==set(covers[p])|{hole};tag='cell_cover'
        stats[tag]+=1
    print(json.dumps(dict(wire_sha256=digest(data),checked_inputs=len(ids),classes=stats,
                          verified_mask_nodes=sum(x['search_nodes'] for x in masks),masks=masks),indent=2))
if __name__=='__main__':main()

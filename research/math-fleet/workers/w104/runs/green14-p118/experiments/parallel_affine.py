"""Batched affine red-pair propagation with independent pivots in each lane."""
import argparse
import json
import random
import time
from pathlib import Path
from affine_modules import mark

BOARD = 218

def stripe(width, rows, lanes):
    return lanes * (((1 << (width*rows))-1)//((1 << width)-1))

def scatter(width, data):
    result=0
    for lane,value in enumerate(data):
        while value:
            low=value & -value
            result |= 1 << ((low.bit_length()-1)*width + lane)
            value ^= low
    return result

def gather(width, rows, packet, lane):
    return sum(((packet >> (i*width+lane)) & 1)<<i for i in range(rows))

def barrel(x, width, rows, bits, direction, power=0):
    full=(1<<(rows*width))-1
    x &= full
    for j,selected in enumerate(bits):
        if not selected:continue
        mask=stripe(width,rows,selected)
        amount=width << (j+power)
        y=x<<amount if direction=='left' else x>>amount
        x=(x&(full^mask)) | (y&mask)
    return x

def advance(width, states, pivots):
    active=(1<<width)-1
    bits=[sum(1<<i for i,p in enumerate(pivots) if p>>j&1) for j in range(8)]
    mirror,twice,evens,odds,blue=states
    end1=barrel(mirror,width,653,bits,'left',power=1)>>(218*width)
    end2=barrel(twice,width,435,bits,'right')
    parity=stripe(width,218,bits[0])
    half=(evens & ~parity) | ((odds<<width) & parity)
    middle=barrel(half,width,218,bits[1:],'left')
    point=barrel(active,width,218,bits,'left')
    blue |= (end1 | end2 | middle)&((1<<(218*width))-1)&~point
    mirrored=barrel(active<<(218*width),width,219,bits,'right')
    doubled=barrel(active,width,435,bits,'left',power=1)
    halves=barrel(active,width,109,bits[1:],'left')
    return (mirror|mirrored,twice|doubled,evens|(halves&~parity),odds|(halves&parity),blue)

def verify():
    rng=random.Random(202612051605)
    sizes=(219,435,109,109,218)
    reports=[]
    for width in [1,2,3,7,16,31,64,129]:
        scalar=[(0,0,0,0,0)]*width
        packed=(0,0,0,0,0)
        checked=0
        for turn in range(20):
            pivots=[rng.randrange(218) for _ in range(width)]
            if turn==0:pivots=[0 if i%2==0 else 217 for i in range(width)]
            if turn==1:pivots=[217 if i%2==0 else 0 for i in range(width)]
            scalar=[mark(s,p,True) for s,p in zip(scalar,pivots,strict=True)]
            packed=advance(width,packed,pivots)
            for i,values in enumerate(scalar):
                assert tuple(gather(width,size,bits,i) for size,bits in zip(sizes,packed))==values
                checked+=1
        reports.append({'lanes':width,'updates':checked,'max_coordinate':217})
    return reports

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--output',type=Path,required=True);a=p.parse_args()
    start=time.monotonic();reports=verify()
    result={'rows':reports,'total_lane_updates':sum(r['updates'] for r in reports),
            'arbitrary_pivot_bit_planes':8,'fields_compared':5,'seconds':round(time.monotonic()-start,3)}
    a.output.write_text(json.dumps(result,indent=2)+'\n');print(result,flush=True)

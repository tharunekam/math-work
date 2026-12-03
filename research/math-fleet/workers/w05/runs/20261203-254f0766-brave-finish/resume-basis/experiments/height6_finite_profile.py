"""Propose compact height-six integer rows at finite normalized dimensions."""
from fractions import Fraction
from math import comb
import argparse,json,sys
from height6_weighted import banned,certify,segments,signature,bitmap
from height6_band_probe import old_height

def stage(s,milli,bits=19,try_general=True):
    sep=banned(s,min(s,bits),milli)
    allow=~(sep|1);d0=(allow&-allow).bit_length()-1
    ds=[d0]
    if try_general:ds += [2**19,2**20]
    best=None
    for e in range(3,min(s,15)):
        W=(1<<(s-e))+1
        choices=[]
        for d in ds:
            for sh in [0,d//2]:
                ub,p,den,K=certify(s,W,d,sh,sep)
                if ub<W:choices.append((ub,d,sh,p,den,K))
        segments.cache_clear()
        if not choices:break
        ub,d,sh,p,den,K=min(choices)
        best=[s,W,d,sh,min(s,bits),milli,p,den,K,ub,d0]
    banned.cache_clear();old_height.cache_clear()
    print(json.dumps(best),flush=True)
    return best

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('stages',nargs='+',help='stage/milli');parser.add_argument('--bits',type=int,default=19);parser.add_argument('--zero-only',action='store_true');x=parser.parse_args()
    for yz in x.stages:
        s,m=map(int,yz.split('/'));stage(s,m,x.bits,not x.zero_only)

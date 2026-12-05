"""Compute conservative terminal chain capacities using forced ordinary prime profiles."""
import argparse
from bisect import bisect_right
from fractions import Fraction as F
from hashlib import sha256
import json
from math import prod
from pathlib import Path
from replay_terminal_openssl import FermatBaseTwo

BASE = {3,5,7,13,127,211,421}
EXTRAS = ((3301,8191,16381,26407),(3391,6781,13567,53887),
          (3391,8191,13567,16381),(3391,8191,13567,27127))
INPUT = '16e4f9c53501624b63e19f300e9aba64126bd9fae6ff14115bb4be1524492c31'


def candidates(path, limit):
    raw=path.read_bytes()
    if sha256(raw).hexdigest()!=INPUT:raise ValueError("Input terminal list digest changed")
    pairs=[tuple(map(int,s.split())) for s in raw.decode().splitlines()[:-1]]
    test=FermatBaseTwo();out=[]
    try:
        if not test.lib.BN_set_word(test.base,3): raise RuntimeError("setting base three")
        for u,v in pairs:
            t=(53**v<<u)-1
            if t >= 1<<limit:continue
            if t==3 or test.test(t):out.append((u,v,t))
    finally:test.close()
    return out


def bound(rows,bits,C):
    M=1<<bits
    powers=[1]
    while powers[-1]*53<=M:powers.append(53*powers[-1])
    w=prod(F(p+1,p) for p in C)
    cutoff=w/(2-w)
    caps=[]
    for u,v,t in rows:
        if t>=M or t==3 or (t not in C and t<=cutoff):continue
        d=max(0,bisect_right(powers,(M-2)//(2*(t-1)))-1)
        caps.append((u,v,t,v+d))
    return caps


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('pairs',type=Path);ap.add_argument('upper',type=int)
    ap.add_argument('output',type=Path)
    a=ap.parse_args();rows=candidates(a.pairs,a.upper)
    a.output.write_text(''.join(f'{u} {v}\n' for u,v,t in rows))
    for b in range(2048,a.upper+1):
        vs=[sum(p[3] for p in bound(rows,b,BASE|set(ext))) for ext in EXTRAS]
        if b%10==0 or b==2048 or (max(vs)>=262144 and max(prev)<262144):
            print(b, len([1 for u,v,t in rows if t<1<<b]), vs,flush=True)
        prev=vs

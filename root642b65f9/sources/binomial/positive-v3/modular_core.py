#!/usr/bin/env python3
"""List every folded assignment on the 15 columns visible modulo 690899083."""
from collections import defaultdict,Counter
from hashlib import sha256
from itertools import product
from math import comb,gcd
from pathlib import Path
import argparse,json

def half_states(weights,q):
    states=[(0,0)]
    for w in weights:states=[((s+a*w)%q,5*code+a+2) for s,code in states for a in range(-2,3)]
    return states

def decode(code,n):
    v=[]
    for _ in range(n):code,d=divmod(code,5);v.append(d-2)
    assert code==0;return v[::-1]

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--out',type=Path);ap.add_argument('--replay',type=Path);args=ap.parse_args()
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    q=690899083;w=[comb(147,k) for k in range(74)];T,f=0,1
    for _ in range(147):T,f=f,T+f
    ix=[i for i,z in enumerate(w) if z%q];remaining=[i for i in range(74) if i not in ix]
    assert len(ix)==15 and gcd(*(w[i] for i in remaining))==q
    half=len(ix)//2;table=defaultdict(list);radix=5**(len(ix)-half)
    for s,c in half_states([w[i]%q for i in ix[:half]],q):table[s].append(c)
    answers=[]
    for s,c in half_states([w[i]%q for i in ix[half:]],q):
        for h in table.get((T-s)%q,()):answers.append(h*radix+c)
    answers.sort();assert len(answers)==len(set(answers))
    full=[decode(c,len(ix)) for c in answers];assert all((sum(a*w[i] for i,a in zip(ix,v,strict=True))-T)%q==0 for v in full)
    costs=Counter(sum(map(abs,v)) for v in full);odds=Counter(sum(a%2 for a in v) for v in full)
    art={'n':147,'q':q,'core':ix,'remaining':remaining,'digits':'row entry x_i equals the corresponding most-significant-first base-5 digit minus 2, left-padded to 15 digits','half_enumeration':[5**half,radix],'rows_as_base5_codes':answers,'count':len(answers),'cost_histogram':dict(sorted((str(a),c) for a,c in costs.items())),'odd_count_histogram':dict(sorted((str(a),c) for a,c in odds.items()))}
    if args.out:args.out.write_text(json.dumps(art,separators=(',',':'))+'\n')
    if args.replay:assert json.loads(args.replay.read_bytes())==art
    print(json.dumps({k:art[k] for k in ('core','q','count','cost_histogram','odd_count_histogram')}))
if __name__=='__main__':main()

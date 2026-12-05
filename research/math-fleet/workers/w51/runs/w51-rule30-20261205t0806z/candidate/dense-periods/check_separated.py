"""Rebuild the 21 nine-black reset contexts and replay all negative singleton cases."""
from argparse import ArgumentParser
from pathlib import Path
from itertools import product
import json
import re

p=ArgumentParser(); p.add_argument('--verify',type=Path,required=True);root=p.parse_args().verify
src=(root/'W51BlackSeparated.lean').read_text()
wit=(root/'W51BlackBurstWitness.lean').read_text()
def literal(src, name):
    block=src.split('def '+name+' ',1)[1].split('\n\n',1)[0]
    return int(re.search(r'0x([0-9a-f]+)',block)[1],16)
def field(num,width,idx):
    return (num>>(width*idx)) % 2**width
def temporal(w):
    return sum(int(c)<<i for i,c in enumerate(w))
def six(seq):
    layers=[set(range(64))]
    for b in seq:
        new=set()
        for v in layers[-1]:
            for z in (0,1):
                q=[int(b)]+[(v>>i)&1 for i in range(6)]+[z]
                new.add(sum((q[i-1]^(q[i] or q[i+1]))<<(i-1) for i in range(1,7)))
        layers.append(new)
    return layers
def run(w,seed):
    for b in w:
        seed=((seed<<1)|int(b))^(seed|(seed>>1))
    return seed&1
good=[];bad=[];contexts={}
for l in range(1,7):
    for ds in product('01',repeat=l):
        burst=''.join(ds)
        if burst[0]!='0' or burst[-1]!='0':continue
        failed=[]
        for j,b in enumerate(ds):
            if b=='1':continue
            prefix=burst[:j];drive='1'*9+prefix
            layers=six(drive);colors={v&1 for v in layers[-1]}
            if len(colors)>1:
                assert len({run(drive,seed) for seed in (0,3,4)})==2
                failed.append(j)
            else:contexts[prefix]=next(iter(colors))
        if failed:bad.append((burst,failed[0]))
        else:good.append(burst)
assert len(good)==21 and len(bad)==11
ordered=sorted({s[:j] for s in good for j,b in enumerate(s) if b=='0'},key=lambda x:(len(x),x))
assert len(ordered)==21
lens=literal(src,'length');words=literal(src,'bits');mapping=literal(src,'which')
size=literal(src,'duration');drivers=literal(src,'driver');pred=literal(src,'predicted')
raw=src.split('private def masks : Nat → Nat\n',1)[1].split('  | _ => 0',1)[0]
masks={int(i):int(v,16) for i,v in re.findall(r'  \| ([0-9]+) => 0x([0-9a-f]+)',raw)}
for i,prefix in enumerate(ordered):
    d='1'*9+prefix
    assert field(size,4,i)==len(d) and field(drivers,14,i)==temporal(d) and field(pred,1,i)==contexts[prefix]
    assert sum(sum(1<<x for x in layer)<<(64*t) for t,layer in enumerate(six(d)))==masks[i]
for i,w in enumerate(good):
    assert field(lens,3,i)==len(w) and field(words,6,i)==temporal(w)
    for j,b in enumerate(w):
        if b=='0':assert ordered[field(mapping,5,6*i+j)]==w[:j]
badlens=literal(wit,'badLength');badwords=literal(wit,'badWord');badphase=literal(wit,'whiteTick')
entries=literal(wit,'entry');rows=[1]
for _ in range(723):
    r=rows[-1];rows.append((r<<2)^((r<<1)|r))
maxage=maxcol=0
for i,(burst,j) in enumerate(bad):
    assert field(badlens,3,i)==len(burst) and field(badwords,6,i)==temporal(burst) and field(badphase,3,i)==j
    for b in (0,1):
        record=field(entries,20,2*i+b);A,J=record%1024,record//1024
        raw='1'*9+burst
        assert all((rows[A+k]>>(J+k))&1==int(v) for k,v in enumerate(raw))
        assert (rows[A+9+j]>>(J+10+j))&1==b
        maxage=max(maxage,A+len(raw)-1);maxcol=max(maxcol,abs(J-A))
assert (maxage,maxcol)==(723,470)
print(json.dumps({'burst_count':32,'predictable':good,'counterexamples':[s for s,j in bad],
    'distinct_white_prefixes':len(ordered),'singleton_counterexample_occurrences':22,
    'last_spacetime_age':maxage,'max_abs_column':maxcol,'separator_black_ticks':9},sort_keys=True))

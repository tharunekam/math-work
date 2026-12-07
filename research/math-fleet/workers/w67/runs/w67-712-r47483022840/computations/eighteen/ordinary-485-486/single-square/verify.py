"""Verify the single-square repair geometry for the complete E485 orientations."""
import collections
import gzip
import hashlib
import itertools
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

root=Path(sys.argv[1])
triples=list(itertools.combinations(range(18),3))
allbits=(1<<18)-1
def bits(s):
    while s:
        v=s&-s
        yield v.bit_length()-1
        s-=v
def geometry(r):
    inc=[0]*18
    for i,row in enumerate(r):
        for j in bits(row):
            assert not (r[j]>>i)&1
            inc[j]|=1<<i
    part=[allbits^(row|inc[i]) for i,row in enumerate(r)]
    if any(part[i]!=part[j] for i in range(18) for j in bits(part[i])):return None,None
    squares=set()
    for i in range(18):
        for j in bits(part[i] & ~((2<<i)-1)):
            X,Y=r[i]&inc[j],r[j]&inc[i]
            for u in bits(X):
                for v in bits(Y&part[u]): squares.add(tuple(sorted((i,j,u,v))))
    return part,squares
def identity(a,b,c,d,ds):
    t=(a,b,c,d);weights=(c*d,a*d,a*b,b*c)
    costs=[t[i]*t[(i+1)%4]*(t[i]+t[(i+1)%4]+2*(ds[(i+1)%4]-ds[i])) for i in range(4)]
    assert sum(x*y for x,y in zip(weights,costs))==2*a*b*c*d*sum(t)
    assert sum(weights)*(6*a*b*d)-3*sum(x*y for x,y in zip(weights,costs))==6*a*b*d*(a*(b+d)-c*(a+c))
def main():
    inputs={f:hashlib.sha256((root/f).read_bytes()).hexdigest() for f in ('485.words','485-all-rows.gz')}
    words=(root/'485.words').read_text().splitlines()
    masks=[[sum(1<<v for v in t) for t,yes in zip(triples,w) if yes=='1'] for w in words]
    assert len(words)==823 and all(len(x)==485 for x in masks)
    counts=collections.Counter();records=[]
    with gzip.open(root/'485-all-rows.gz','rt') as stream:
        for label,line in enumerate(stream):
            model,*r=map(int,line.split());part,qs=geometry(r)
            counts['all']+=1
            if part is None:continue
            counts['complete']+=1
            if not qs:continue
            assert len(qs)==1 and {x.bit_count() for x in part}=={6}
            (q,)=qs
            ordinary=set(masks[model])
            accept={sum(1<<v for v in t) for t in triples if all(
                any(not (part[v]>>j)&1 for j in t) and sum((r[v]>>j)&1 for j in t)<=1 for v in t)}
            assert ordinary<=accept and len(accept-ordinary)==1
            (absent,)=accept-ordinary
            c,=set(q)-set(bits(absent))
            a,=(v for v in q if v!=c and (part[c]>>v)&1)
            b,=(v for v in q if (r[a]>>v)&1)
            d,=set(q)-{a,b,c}
            cycle=(a,b,c,d);assert all((r[v]>>cycle[(i+1)%4])&1 for i,v in enumerate(cycle))
            for flip in range(1,15):
                h=r.copy()
                for i,u in enumerate(cycle):
                    if not (flip>>i)&1:continue
                    v=cycle[(i+1)%4]
                    h[u]^=1<<v;h[v]^=1<<u
                pp,ss=geometry(h);assert pp==part and not ss
                counts['valid_square_free_reorientations']+=1
            records.append([label,model,a,b,c,d])
    assert counts=={'all':32891,'complete':14718,'valid_square_free_reorientations':3556} and len(records)==254
    for t in itertools.product(range(5),repeat=4):
        identity(*t,(Q(1,7),Q(2,9),Q(5,8),Q(15,47)))
    return dict(source_sha256=inputs,counts=counts,affected_assignments=len(records),affected_ordinary_models=len({p[1] for p in records}),sample_identities=625,cycles=records)
if __name__=='__main__': print(json.dumps(main(),indent=2))

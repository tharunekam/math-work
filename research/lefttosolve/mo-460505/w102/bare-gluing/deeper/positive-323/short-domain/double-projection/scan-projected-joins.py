"""Check signed joins and small translation periods on the seven new flag maps."""
from array import array
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse
import collections
import hashlib
import json

N,F=2187,3481
@lru_cache(None)
def smalladd(x,y):
    return (x+y)%3 + (3*smalladd(x//3,y//3) if x or y else 0)
def add(x,y):return smalladd(x%81,y%81)+81*smalladd(x//81,y//81)
neg=[add(x,x) for x in range(N)]
def sub(x,y):return add(x,neg[y])
def rep(x):return min(x,neg[x])

def check(t,k,flag_file,geometry,source):
    b=flag_file.read_bytes()
    native=array('h');native.frombytes(geometry[:2*N])
    for path in (source/f'first-{k}.tsv',source/f'second-{t}.tsv'):
        for line in path.read_text().splitlines():
            d,s=map(int,line.split())
            assert native[d]<0 or native[d]==s
            native[d]=native[neg[d]]=s
    points=[[x for x,v in enumerate(b[i*N:(i+1)*N]) if v==1]for i in range(F)]
    for f,P in enumerate(points):
        for x,y in combinations(P,2):
            d=sub(x,y);u=native[d]
            if u<0:continue
            z=sub(u,add(x,y))
            if b[f*N+z]==2:
                return dict(kind="signed_join",f=f,x=x,y=y,z=z,axis=rep(d),total=u)
    # Register each positive triple modulo translation. Try each source anchor;
    # the minimum sorted relative pair is canonical (multiple anchors for affine lines).
    triples=collections.defaultdict(list)
    for f,P in enumerate(points):
        for tri in combinations(P,3):
            anchors=[]
            for x in tri:
                pair=sorted(sub(y,x) for y in tri if y!=x)
                anchors.append((pair[0],pair[1],x))
            a,b1=min(z[:2] for z in anchors)
            for aa,bb,x in anchors:
                if (aa,bb)==(a,b1):triples[(a,b1)].append((f,x))
    matched=separated=0
    # A separated pair of translated owners sharing a triple forces a signed line.
    # A second compulsory plane's two positives and an exterior can refute that line.
    witnesses={}
    for (a,c),cells in triples.items():
        if len(cells)<2:continue
        s=add(a,c); axes=[rep(a),rep(c),rep(sub(a,c))]
        for i,(f,x) in enumerate(cells):
            for h,y in cells[:i]:
                if f==h and x==y:continue
                matched+=1;shift=sub(y,x)
                witness=None
                for z in points[f]:
                    if b[h*N+add(z,shift)]==2:
                        witness=(f,x,h,y,z);break
                if not witness:
                    for z in points[h]:
                        if b[f*N+sub(z,shift)]==2:
                            witness=(h,y,f,x,z);break
                if not witness:continue
                separated+=1
                out=dict(triple=[0,a,c],owners=witness,axes=axes,total=s)
                for d in axes:
                    if native[d]>=0 and native[d]!=s:
                        return dict(kind="separated_known_noncollinear",axis=d,known=native[d],**out)
                    if d in witnesses and witnesses[d]["total"]!=s:
                        return dict(kind="incompatible_forced_sums",axis=d,first=witnesses[d],second=out)
                    witnesses[d]=out
    for f,P in enumerate(points):
        for x,y in combinations(P,2):
            d=rep(sub(x,y))
            if d not in witnesses:continue
            w=witnesses[d];z=sub(w["total"],add(x,y))
            if b[f*N+z]==2:
                return dict(kind="separated_three_plane",line=w,denying_plane=f,positive_pair=[x,y],exterior=z,axis=d)
    forced={(min(w["axes"]),w["total"]) for w in witnesses.values() if native[min(w['axes'])]<0}
    return dict(kind="bounded",matched=matched,separated=separated,
                new_forced_signed_families=[witnesses[d] for d,s in sorted(forced)])

def main():
    p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('geometry',type=Path)
    p.add_argument('nine_results',type=Path);p.add_argument('output',type=Path)
    a=p.parse_args();result=[]
    for row in json.loads(a.nine_results.read_bytes()):
        if 'flags_sha256' not in row:continue
        t=row['total'];flag=a.source/f'result-{t}.bin'
        assert hashlib.sha256(flag.read_bytes()).hexdigest()==row['flags_sha256']
        r=check(t,row['primary_model'],flag,a.geometry.read_bytes(),a.source)
        result.append([t,r]);a.output.write_text(json.dumps(result,separators=(',',':'))+'\n')
        print(t,r['kind'],flush=True)
if __name__=='__main__':main()

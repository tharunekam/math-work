"""Reconstruct every product-graph cycle, verify the lifted rational squares, and check source parameter counts."""
import argparse
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import hashlib,json,math
from asymmetric_report import certificate
from catalog_external_seeds import normalize
from transpose_search import rational_square


def directions(H):
    return {max(F(m*m-n*n,2*m*n),F(2*m*n,m*m-n*n)) for m in range(2,H+1)
            for n in range(1+(m%2),m,2) if math.gcd(m,n)==1}


def direction_count(H):
    phi=list(range(H+1))
    for p in range(2,H+1):
        if phi[p]==p:
            for i in range(p,H+1,p):phi[i]=phi[i]//p*(p-1)
    return sum(phi[m] if m%2==0 else phi[m]//2 for m in range(2,H+1))


def brute(H):
    ds=sorted(directions(H));neigh=defaultdict(set)
    for i,q in enumerate(ds):
        for p in ds[i:]:
            z=p*q;w=p/q
            assert rational_square(1+z*w) and rational_square(1+z/w)
            neigh[z].add(w);neigh[w].add(z)
    good={z for z,v in neigh.items() if len(v)>=2}
    mesh={z:v&good for z,v in neigh.items() if z in good}
    cycles=set();by_pair={}
    for z,v in mesh.items():
        for p,q in combinations(sorted(v),2):
            for old in by_pair.get((p,q),[]):cycles.add(tuple(sorted([p,q,old,z])))
            by_pair.setdefault((p,q),[]).append(z)
    return dict(directions=len(ds),edges=sum(len(v) for v in neigh.values())//2,retained=len(good),
                remaining_edges=sum(map(len,mesh.values()))//2,cycles=len(cycles))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--full',nargs='+',type=Path,required=True)
    p.add_argument('--classes',nargs='*',type=Path,default=[])
    p.add_argument('--out',type=Path,required=True);p.add_argument('--brute-height',type=int,required=True)
    a=p.parse_args();checked=[];witnesses=[];near=[];cross=brute(a.brute_height)
    for f in [*a.full,*a.classes]:
        cs=[];summary=None
        for line in f.read_text().splitlines():
            ty,*fields=line.split()
            if ty=='progress':continue
            if ty=='summary':
                H,b,n,edges,rep,retain,remaining,collisions,nnear=map(int,fields)
                assert n==direction_count(H) and edges==n*(n+1)//2
                if H==a.brute_height:
                    assert (n,edges,retain,remaining)==tuple(cross[k] for k in ['directions','edges','retained','remaining_edges'])
                summary=dict(height=H,directions=n,edges=edges,buckets=b,repeated_hash_endpoints=rep,
                             retained_vertices=retain,remaining_edges=remaining,hash_collision_groups=collisions,near=nnear)
                continue
            if ty=='class':
                H,K,n,pairs,active,remaining,coll=map(int,fields);cs.append(dict(height=H,class_id=K,directions=n,pairs=pairs,vertices=active,remaining=remaining,hash_collisions=coll));continue
            v=list(map(F,fields))
            if ty=='near':v.append(F(1))
            else:assert ty=='five'
            z,x,w,t=v;C=z
            L=sorted({z,1/z,x,1/x});R=sorted({w,1/w,t,1/t})
            assert all(rational_square(y/C) for y in L+R) and all(rational_square(1+y*r) for y in L for r in R)
            rr=[F(0),*[C/y for y in L]];cc=[F(0),*[C*y for y in R]]
            assert all(rational_square(i+j) for i in rr for j in cc)
            if len(rr)==len(cc)==5:
                cert=certificate(rr,cc);witnesses.append(cert);print('FIVE',json.dumps(cert),flush=True)
            else:near.append(normalize(rr,cc,dict(source=f.name,vertices=list(map(str,v)))))
        if cs:
            assert all(s['directions']==direction_count(cs[0]['height']) for s in cs)
            summary=dict(height=cs[0]['height'],directions=cs[0]['directions'],selected_classes=len(cs),
                         pairs=sum(r['pairs'] for r in cs),exact_counts=cs)
        assert summary or witnesses
        checked.append(dict(file=f.name,sha256=hashlib.sha256(f.read_bytes()).hexdigest(),summary=summary))
    a.out.write_text(json.dumps(dict(brute=cross,checked=checked,near=near,witnesses=witnesses),indent=2)+'\n')
    print(cross,'verified',len(checked),'campaigns')

if __name__=='__main__':main()

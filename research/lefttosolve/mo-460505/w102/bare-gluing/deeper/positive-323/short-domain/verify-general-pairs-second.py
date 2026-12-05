"""Replay second-round common-pair and conditional-plane obstructions in original coordinates."""
from array import array
from base64 import b64decode
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path
from struct import Struct
import argparse
import json
import sys
import zlib

HERE=Path(__file__).resolve().parent
V=2187


def load(name):
    return json.loads((HERE/name).read_bytes())


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--groups',type=Path,required=True)
    p.add_argument('--first-signed-union',type=Path,required=True)
    p.add_argument('--export-dir',type=Path)
    a=p.parse_args()
    raw=a.groups.read_bytes()
    assert sha256(raw).hexdigest()=='ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93'
    K=array('I');K.frombytes(raw)
    if sys.byteorder!='little':K.byteswap()
    spec=spec_from_file_location('geometry',HERE/'verify-nonvector-fragments.py')
    g=module_from_spec(spec);spec.loader.exec_module(g)
    info=load('direct-census.json')
    F=[set(pts) for _,pts,_ in g.checked_rows(info,load('bare-unconditional-merged-planes.json'),load('nonvector-fragments.json'))]
    D=g.relations.geometry(info['sample_record'])
    add,sub,neg=g.add,g.sub,g.neg
    def axes(x,y,z):
        return {min(sub(a,b),sub(b,a)) for a,b in combinations((x,y,z),2)}
    def bit(mask,n):return bool(mask[n//8] & (1<<(n%8)))
    def mark(mask,n):mask[n//8]|=1<<(n%8)
    active=bytearray(a.first_signed_union.read_bytes())
    assert sha256(active).hexdigest()=='20e1724d820b921072d543238747ce9cf894e691d2c9903ee6f3f21a683d230a'
    stage=load('../nonvector-plane-1/native-pair-census/pencil-41/fragment-intersections.json')
    for t in stage['precluded_large_cases']+stage['new_excluded']:
        for q in axes(0,41,sub(t,41)):mark(active,q*V+t)
    assert sha256(active).hexdigest()=='4175352d65ff12fbcff83540ee40b2b02b0832cbd8a4273046a71cd53525d7f8'
    old=load('general-pair-equivalences.json')
    ns=set(load('nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443,326,1058,484,52}|set(old['new_short_directions'])
    doc=load('general-pairs-second-census.json')
    links={}
    def find(q):
        path=[]
        while q in links:
            path.append(q);q=links[q]
        for s in path:links[s]=q
        return q
    def cls(f,x):return find(K[f*V+x])
    def incompatible(A,t):
        return any((d in D and D[d]!=t) or (not t and d in ns) or bit(active,d*V+t) for d in A) or (t and D.get(min(t,neg[t]))==0)
    def nonlinear(x,y,z):
        return len({x,y,z})==3 and incompatible(axes(x,y,z),add(x,add(y,z)))
    def edge(row,validate):
        f,h,d,x,y,u,v=row
        s=sub(x,y)
        if validate:
            assert x in F[f] and add(x,d) in F[f] and u in F[f] and nonlinear(x,add(x,d),u)
            assert y in F[h] and add(y,d) in F[h] and v in F[h] and nonlinear(y,add(y,d),v)
        return cls(f,add(v,s)),cls(h,sub(u,s))
    def merge(row,validate):
        left,right=edge(row,validate)
        assert left!=right
        links[max(left,right)]=min(left,right)
    olddata=zlib.decompress(b64decode(old['data_zlib_base64']))
    assert sha256(olddata).hexdigest()==old['bytes_sha256']
    oldEdge=Struct('<7H')
    for i in range(old['number_of_edges']):merge(oldEdge.unpack_from(olddata,oldEdge.size*i),False)
    ext=load('general-pair-exteriors.json')
    extmask=zlib.decompress(b64decode(ext['bitmask_zlib_base64']))
    assert sha256(extmask).hexdigest()=='7a293f5227842e7a3d6e12a4d093a3a01c4944185eeb2c084455015e3847c88a'
    for row in doc['canonical_edges']:merge(row,True)
    positive={cls(f,x) for f,pts in enumerate(F) for x in pts}
    outside=set()
    for i,b in enumerate(extmask):
        while b:
            low=b&-b;idx=i*8+low.bit_length()-1
            outside.add(find(K[idx]));b-=low
    assert not (positive&outside)
    def common(c,pr):
        f,h,d,x,y,z,disjoint=pr
        assert x in F[f] and add(x,d) in F[f] and y in F[h] and add(y,d) in F[h]
        y1=add(x,d);s=sub(x,y)
        assert len({x,y1,z})==3
        assert cls(f,z) in positive|{c} and cls(h,sub(z,s)) in positive|{c}
        typ,p=disjoint
        if typ=='left':assert p in F[f] and cls(h,sub(p,s)) in outside
        elif typ=='right':assert p in F[h] and cls(f,add(p,s)) in outside
        else:assert typ=='period' and f==h and s and min(s,neg[s])==p and p in ns
        return axes(x,y1,z),add(x,add(y1,z))
    for c,why,*parts in doc['shared_condition_obstructions']:
        assert c not in positive
        A,t=common(c,parts[0])
        if why=='prior':assert incompatible(A,t)
        else:
            assert why=='collision'
            B,v=common(c,parts[1])
            assert t!=v and A&B
        outside.add(c)
    requests={r[0] for r in doc['plane_identity_obstructions']}
    occurrences={c:{} for c in requests}
    for i,k in enumerate(K):
        c=find(k)
        if c in requests:
            f,x=divmod(i,V);occurrences[c].setdefault(f,[]).append(x)
    for c,why,edges in doc['plane_identity_obstructions']:
        assert c not in positive
        adjacency={}
        for f,h,s,d,x,y,u,v in edges:
            assert sub(x,y)==s and edge((f,h,d,x,y,u,v),True)==(c,c)
            adjacency.setdefault(f,[]).append((h,s));adjacency.setdefault(h,[]).append((f,neg[s]))
        desired=dict(why['nodes'])
        root=why['nodes'][0][0]
        assert desired[root]==0
        shifts={root:0};queue=[root];periods=set()
        for f in queue:
            for h,s in adjacency[f]:
                q=add(shifts[f],s)
                if h not in shifts:shifts[h]=q;queue.append(h)
                elif shifts[h]!=q:
                    r=sub(shifts[h],q);periods.add(min(r,neg[r]))
        assert desired==shifts
        if why['type']=='period':
            assert len(periods)>1 or periods&ns
            outside.add(c);continue
        X=set()
        for f,s in shifts.items():
            X.update(add(x,s) for x in F[f])
            X.update(add(x,s) for x in occurrences[c].get(f,()))
        for r in periods:
            X={add(x,v) for x in X for v in (0,r,neg[r])}
        if len(X)<28:
            changed=True
            while changed and len(X)<28:
                before=len(X)
                for x,y in combinations(sorted(X),2):
                    d=sub(x,y)
                    if d in D:X.add(sub(D[d],add(x,y)))
                changed=len(X)>before
        if why['type']=='oversized':assert len(X)>=28
        elif why['type']=='outside':
            f,z=why['f'],why['point']
            assert f in shifts and (len(X)>=28 or (add(z,shifts[f]) in X and cls(f,z) in outside))
        else:
            assert why['type']=='nonshort'
            xs=why['xyz']
            assert len(X)>=28 or (set(xs)<=X and len(set(xs))==3 and add(xs[0],add(xs[1],xs[2]))==0 and next(iter(axes(*xs))) in ns)
        outside.add(c)
    data=zlib.decompress(b64decode(doc['signed_witnesses_zlib_base64']))
    assert sha256(data).hexdigest()==doc['signed_witnesses_sha256'] and len(data)==12*doc['new_orbits']
    delta=bytearray(len(active));shorts=[]
    for d,t,f,x,y,z in Struct('<6H').iter_unpack(data):
        assert x!=y and x in F[f] and y in F[f] and cls(f,z) in outside and not bit(extmask,f*V+z)
        A=axes(x,y,z)
        assert t==add(x,add(y,z)) and len(A)==(3 if t else 1) and d==min(A)
        for q in A:
            n=q*V+t;assert not bit(active,n) and not bit(delta,n);mark(delta,n)
        if not t:shorts.append(d)
    assert sha256(delta).hexdigest()==doc['new_mask_sha256'] and sorted(shorts)==doc['new_short_directions']
    total=bytes(a|b for a,b in zip(active,delta))
    assert sha256(total).hexdigest()==doc['combined_mask_sha256'] and sum(b.bit_count() for b in total)==doc['combined_signed_cells']
    if a.export_dir:
        a.export_dir.mkdir(parents=True,exist_ok=True)
        (a.export_dir/'signed-delta.bin').write_bytes(delta)
        (a.export_dir/'combined.bin').write_bytes(total)
        final=bytearray(len(extmask))
        for i,k in enumerate(K):
            if find(k) in outside:mark(final,i)
        (a.export_dir/'exterior.bin').write_bytes(final)
    print('Verified',len(doc['canonical_edges']),'new equivalences and',doc['new_orbits'],'signed orbits, now',doc['combined_signed_cells'],'signed cells.')


if __name__=='__main__':
    main()

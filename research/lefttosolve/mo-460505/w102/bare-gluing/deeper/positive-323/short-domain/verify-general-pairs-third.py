"""Check the subsequent signed-orbit exclusions using the prior certified exterior table."""
import argparse
from array import array
from base64 import b64decode
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations
import json
from pathlib import Path
from struct import Struct
import sys
import zlib
H=Path(__file__).resolve().parent
V=2187


def load(f):return json.loads((H/f).read_bytes())


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ('groups','previous-exterior','previous-signed'):
        ap.add_argument('--'+n,type=Path,required=True)
    ap.add_argument('--export',type=Path)
    args=ap.parse_args()
    raw=args.groups.read_bytes()
    assert sha256(raw).hexdigest()=='ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93'
    K=array('I');K.frombytes(raw)
    if sys.byteorder!='little':K.byteswap()
    spec=spec_from_file_location('g',H/'verify-nonvector-fragments.py');g=module_from_spec(spec);spec.loader.exec_module(g)
    direct=load('direct-census.json')
    D=g.relations.geometry(direct['sample_record'])
    F=[set(p) for _,p,_ in g.checked_rows(direct,load('bare-unconditional-merged-planes.json'),load('nonvector-fragments.json'))]
    add,sub,neg=g.add,g.sub,g.neg
    doc=load('general-pairs-third-census.json')
    def axes(x,y,z):return {min(sub(p,q),sub(q,p)) for p,q in combinations((x,y,z),2)}
    def mark(b,i):b[i//8]|=1<<(i%8)
    def bit(b,i):return bool(b[i//8]&(1<<(i%8)))
    mask=bytearray(args.previous_signed.read_bytes())
    assert sha256(mask).hexdigest()=='f7c423b19275d83cb9077064ccf70e4236dd0dc297bd289c7e456c7d423d1962'
    for d,t in [[41,t] for t in doc['six_d41_orbits']]+load('shared-pair-signed-physical.json')['new_beyond_470683']:
        for a in axes(0,d,sub(t,d)):mark(mask,a*V+t)
    assert sha256(mask).hexdigest()=='6ffc8ac23bc0b56cb4d69e03eeb26ba1a9a785248c18289185c13d73af789bef'
    former=load('general-pair-equivalences.json');second=load('general-pairs-second-census.json')
    ns=set(load('nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443,326,1058,484,52}|set(former['new_short_directions'])|set(second['new_short_directions'])
    def impossible(A,t):
        return any((d in D and D[d]!=t) or (not t and d in ns) or bit(mask,d*V+t) for d in A) or (t and D.get(min(t,neg[t]))==0)
    ext=args.previous_exterior.read_bytes()
    assert sha256(ext).hexdigest()=='89e587f5752bad082f5532a0f04e0f3bdff9290c6e34999fd55a8b2590177c3e'
    links={}
    def find(k):
        route=[]
        while k in links:route.append(k);k=links[k]
        for q in route:links[q]=k
        return k
    def cls(f,x):return find(K[f*V+x])
    def combine(edge,check):
        f,h,d,x,y,u,v=edge;s=sub(x,y)
        if check:
            for a,w,p in ((f,x,u),(h,y,v)):
                assert {w,add(w,d),p}<=F[a] and len({w,add(w,d),p})==3
                assert impossible(axes(w,add(w,d),p),add(w,add(add(w,d),p)))
        a,b=cls(f,add(v,s)),cls(h,sub(u,s))
        assert a!=b
        links[max(a,b)]=min(a,b)
    oldraw=zlib.decompress(b64decode(former['data_zlib_base64']))
    assert sha256(oldraw).hexdigest()==former['bytes_sha256']
    r=Struct('<7H')
    for i in range(former['number_of_edges']):combine(r.unpack_from(oldraw,r.size*i),False)
    for edge in second['canonical_edges']:combine(edge,False)
    outside=set()
    for i,v in enumerate(ext):
        while v:
            q=v&-v;n=8*i+q.bit_length()-1;outside.add(find(K[n]));v-=q
    positive={cls(f,x) for f,pts in enumerate(F) for x in pts}
    for c,A,t,pf in doc['conditional_shared_line_rejections']:
        f,h,d,x,y,z,sep=pf;s=sub(x,y)
        assert {x,add(x,d)}<=F[f] and {y,add(y,d)}<=F[h]
        assert cls(f,z) in positive|{c} and cls(h,sub(z,s)) in positive|{c}
        op,p=sep
        if op=='left':assert p in F[f] and cls(h,sub(p,s)) in outside
        elif op=='right':assert p in F[h] and cls(f,add(p,s)) in outside
        else:assert op=='period' and f==h and s and p==min(s,neg[s]) and p in ns
        assert len({x,add(x,d),z})==3 and set(A)==axes(x,add(x,d),z) and t==add(x,add(add(x,d),z)) and impossible(A,t)
        assert c not in positive;outside.add(c)
    for edge in doc['additional_equivalences']:combine(edge,True)
    positive={find(c) for c in positive};outside={find(c) for c in outside}
    assert not positive&outside
    for c,proof in doc['affine_and_native_rejections']:
        op,f,x,y,z,w=proof
        assert x!=y and c not in positive
        if op=='affine':
            assert w in ns and w==min(sub(x,y),sub(y,x)) and len({x,y,z})==3 and add(x,add(y,z))==0
            A={cls(f,x),cls(f,y),cls(f,z)}
        else:
            assert op=='line' and D[sub(x,y)]==add(x,add(y,z)) and cls(f,z)==w and w in outside
            A={cls(f,x),cls(f,y)}
        assert c in A and A<=(positive|{c})
        outside.add(c)
    delta=bytearray(len(mask))
    for d,t,f,x,y,z in doc['new_signed_witnesses']:
        assert x!=y and x in F[f] and y in F[f] and cls(f,z) in outside and not bit(ext,f*V+z)
        A=axes(x,y,z)
        assert t==add(x,add(y,z)) and d==min(A) and len(A)==3 and t>0
        for a in A:
            n=a*V+t;assert not bit(mask,n) and not bit(delta,n);mark(delta,n)
    assert sha256(delta).hexdigest()==doc['mask_sha256']
    union=bytes(a|b for a,b in zip(mask,delta))
    assert sha256(union).hexdigest()==doc['combined_sha256'] and sum(x.bit_count() for x in union)==doc['combined_cells']
    if args.export:
        args.export.mkdir(exist_ok=True,parents=True)
        (args.export/'signed-delta.bin').write_bytes(delta);(args.export/'combined.bin').write_bytes(union)
    print('Verified',len(doc['new_signed_witnesses']),'additional long orbits, now',doc['combined_cells'],'unique excluded signed cells.')


if __name__=='__main__':main()

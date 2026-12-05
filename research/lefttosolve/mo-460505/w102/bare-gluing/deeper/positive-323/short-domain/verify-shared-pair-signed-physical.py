"""Verify seven ambient signed-line obstructions by their original-coordinate geometric hull derivations."""
import argparse
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
V=2187


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--first-signed-union',required=True,type=Path)
    args=p.parse_args()
    s=spec_from_file_location('geometry',HERE/'verify-nonvector-fragments.py')
    g=module_from_spec(s);s.loader.exec_module(g)
    def load(n):return json.loads((HERE/n).read_bytes())
    base=g.relations.geometry(load('direct-census.json')['sample_record'])
    merged=load('bare-unconditional-merged-planes.json')
    masks=bytearray(args.first_signed_union.read_bytes())
    assert sha256(masks).hexdigest()=='20e1724d820b921072d543238747ce9cf894e691d2c9903ee6f3f21a683d230a'
    def arms(x,y,z):return {min(g.sub(a,b),g.sub(b,a)) for a,b in combinations((x,y,z),2)}
    parent=load('../nonvector-plane-1/native-pair-census/pencil-41/fragment-intersections.json')
    for t in parent['precluded_large_cases']+parent['new_excluded']:
        for a in arms(0,41,g.sub(t,41)):
            n=a*V+t;masks[n//8]|=1<<(n%8)
    doc=load('shared-pair-signed-physical.json')
    assert sha256(masks).hexdigest()==doc['input_signed_mask_sha256']
    def banned(d,t):
        n=d*V+t
        return bool(masks[n//8]&(1<<(n%8)))
    ns0=set(load('nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])
    ns0.update((443,326,1058,484,52,329,974,1025,1053,1103,1297,1328))
    checked=[]
    for row in doc['records']:
        d,t=row['line'];D=dict(base);ns=set(ns0)
        for a in g.relations.differences((0,d,g.sub(t,d))):
            assert D.setdefault(a,t)==t
            ns.add(min(a,g.neg[a]))
        ns.add(min(t,g.neg[t]))
        def nonlinear(T):
            assert len(T)==len(set(T))==3
            u=g.add(T[0],g.add(T[1],T[2]))
            assert any((a in D and D[a]!=u) or (not u and a in ns) or banned(a,u) for a in arms(*T))
        proof=row['proof'];nonlinear(proof['seed']);Q=set(proof['seed']);periods=set()
        for step in proof['steps']:
            typ=step['type']
            if typ=='join':
                x,y=step['pair'];z=step['point']
                assert x!=y and x in Q and y in Q and g.add(x,g.add(y,z))==D[g.sub(x,y)]
                Q.add(z)
            elif typ=='period':
                T=step['triple'];nonlinear(T)
                assert set(T)<=Q and g.add(T[0],g.add(T[1],T[2]))==0
                r=min(g.sub(T[0],T[1]),g.sub(T[1],T[0]))
                assert r==step['direction'];periods.update((r,g.neg[r]))
            elif typ=='translate':
                x=step['old'];u=step['shift'];z=step['point']
                assert x in Q and u in periods and z==g.add(x,u)
                Q.add(z)
            else:
                assert typ=='glue'
                if 'archived_index' in step:
                    initial=[g.add(x,step['archived_shift']) for x in merged['facts'][step['archived_index']]['unconditionally_coplanar_points']]
                else:
                    initial=step['fragment_seed'];nonlinear(initial)
                fragment=g.direct(initial,D)
                T=step['shared']
                assert len(set(T))==len(T) and set(T)<=fragment&Q
                if len(T)==3:nonlinear(T)
                else:assert len(T)==4
                Q.update(fragment)
        endpoint=proof['endpoint']
        assert len(set(endpoint))==28 and set(endpoint)<=Q
        checked.append([d,t,len(Q)])
    assert len(checked)==7
    print('Verified seven independent signed-line obstructions.',checked)


if __name__=='__main__':
    main()

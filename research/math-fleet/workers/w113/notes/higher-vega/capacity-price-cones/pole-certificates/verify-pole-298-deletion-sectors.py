"""Reconstruct every original adjacency needed for the certified vertex deletions."""
import json
import gzip
from pathlib import Path
import sys
import numpy as np


def main(source,certs,packet):
    original=json.loads((source/'original.json').read_bytes())
    V=np.array(original['V'],dtype=np.int64); W=V.sum(1); n=len(V)
    G=np.array([[mask>>i&1 for i in range(16)] for mask in original['G']],dtype=np.int64)
    a=np.concatenate((np.eye(16,dtype=np.int64),np.array(original['rows'],dtype=np.int64)))
    hv=V@a.T
    assert np.min(hv)>=0
    flags=(hv==0)
    incidence=[sum(1<<int(j) for j in np.flatnonzero(row)) for row in flags]
    facet=[int.from_bytes(np.packbits(column,bitorder='little').tobytes(),'little') for column in flags.T]
    base=set(range(n))-set(json.loads((certs/'pole-298-averaged-strict.json').read_bytes())['omitted'])
    joint=json.loads((certs/'pole-298-joint-strict.json').read_bytes())
    hull=base|{r['ray'] for r in joint['cases']}
    assert len(hull)==14263
    pos={tuple(v):i for i,v in enumerate(V)}
    pi=[5,4,3,2,1,0,7,6,12,11,10,9,8,13,14,15]
    assert np.array_equal(G,G[np.ix_(pi,pi)])
    ref=[pos[tuple(v[pi])] for v in V]
    hulls={'joint-strict':hull}
    for name in ('spectral-preserve','spectral-strict','symmetric-strict','averaged-strict'):
        hulls[name]=set(range(n))-set(json.loads((certs/f'pole-298-{name}.json').read_bytes())['omitted'])
    for name,ids in list(hulls.items()):
        hulls[name+'-ref']={ref[i] for i in ids}
    remaining=set(range(n))-hull
    edges={}; memo={}; universe=(1<<n)-1
    for u in remaining:
        adj=set()
        for v,mask in enumerate(incidence):
            if v==u:continue
            f=mask&incidence[u]
            if f.bit_count()<14:continue
            if f not in memo:
                x=f; common=universe
                while x:
                    b=x&-x;x^=b;common&=facet[b.bit_length()-1]
                memo[f]=common.bit_count()==2
            if memo[f]:adj.add(v)
        edges[u]=adj
    rows=json.loads(gzip.decompress(packet.read_bytes()))
    if any('extra' in r for r in rows):
        import importlib.util
        spec=importlib.util.spec_from_file_location('local_conditional',certs/'verify-pole-298-local-conditional.py')
        local=importlib.util.module_from_spec(spec);spec.loader.exec_module(local)
    qtable=np.memmap(source/'rows.u16',dtype='<u2',mode='r',shape=(n,len(original['mixture']),16))
    jm={r['ray']:r for r in joint['cases']}
    conditional=0; conditional_positions=0
    total=0; mixed=0; inherited=0; size=[]
    for row in rows:
        i=row['ray'];ids=row['generators']; proof=row.get('proof',{})
        assert i in remaining and ids==sorted(edges[i]|{i})
        if 'extra' in row:
            conditional_positions+=local.conditional_corner(ids,row['extra'],V,G,original,qtable,ref,base,jm)
            conditional+=1
        elif 'hull' in proof:
            assert set(ids)<=hulls[proof['hull']];inherited+=1
        else:
            mass=W[ids].astype(object);w=V[ids]
            rr=np.zeros((len(ids),len(ids)),dtype=object)
            assert len(proof['tickets'])>0
            for m,z0 in proof['tickets']:
                z=np.asarray(z0,dtype=np.int64)
                assert m>0 and np.all(z>=0) and np.all(z<=2*w) and np.all(z.sum(1)==W[ids])
                rr+=m*(4*np.outer(mass,mass)-25*(z@G@z.T).astype(object));total+=1
            assert np.all(rr>=0);mixed+=len(ids)*(len(ids)+1)//2
        size.append(len(ids));remaining.remove(i)
        for j in edges[i]&remaining:
            edges[j].update(edges[i]-{j});edges[j].remove(i)
    out=dict(original=len(V),strict_full_dimensional_generators=len(hull),
                initial_omitted=n-len(hull),successive_corner_sectors=len(rows),
                inherited_sectors=inherited,physical_tickets=total,
                physical_polarizations=mixed,largest_sector=max(size),remaining=len(remaining))
    if conditional:out.update(conditional_sectors=conditional,conditional_pairs_and_diagonals=conditional_positions)
    return out


if __name__=='__main__':
    print(json.dumps(main(*map(Path,sys.argv[1:])),indent=2))

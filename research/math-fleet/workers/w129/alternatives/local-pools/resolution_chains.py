"""Translate positive RUP evidence into ordered, pivot-free resolution chains.

The decoder receives only a source-clause table and sequences of antecedent IDs.
Each adjacent resolution has exactly one complementary variable. Learned clauses
are reconstructed, and each output is checked to imply its input LRAT clause.
"""
from array import array
from collections import Counter, defaultdict
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'lean'))
from assemble import read_certificate


def tighten(clauses, reasons, subsume):
    boundary=len(clauses)-len(reasons)
    computed=[frozenset(c) for c in clauses[:boundary]]
    reindex=list(range(boundary))
    owner={}
    first=defaultdict(list)
    chains={}
    for i,c in enumerate(computed):
        assert c
        owner[c]=i
        first[min(c)].append(i)
    stats=Counter()
    for k,original in enumerate(reasons,boundary):
        assert k==len(reindex)
        goal=set(clauses[k])
        false=set(goal)
        propagated=[]
        for j in original:
            idx=reindex[j]
            c=computed[idx]
            free=[v for v in c if v not in false]
            if not free:
                start=idx
                break
            assert len(free)==1,(k,j,free)
            v=free[0]
            assert v^1 not in false
            false.add(v^1)
            propagated.append((v,idx))
        else: raise ValueError(f'no conflict for row {k}')
        out=set(computed[start])
        seq=[start]
        for pos,idx in reversed(propagated):
            if pos^1 not in out:continue
            c=computed[idx]
            comp={j for j in c if j^1 in out}
            assert comp=={pos},(k,j,comp)
            out.remove(pos^1)
            out.update(c-{pos})
            seq.append(idx)
        assert out <= goal
        learned=frozenset(out)
        previous=owner.get(learned)
        if previous is None and subsume:
            match=(len(out)+1,0)
            for v in out:
                for idx in first[v]:
                    c=computed[idx]
                    if len(c)>=match[0] or not c<=learned: continue
                    match=(len(c),idx)
            if match[0] <= len(out):
                previous=match[1]
                stats['strict_subsumption_alias']+=1
        if previous is None:
            idx=len(computed)
            computed.append(learned)
            owner[learned]=idx
            if learned:first[min(learned)].append(idx)
            chains[idx]=seq
        else:
            idx=previous
            stats['aliases']+=1
        reindex.append(idx)
        if not computed[idx]:break
    root=reindex[-1]
    assert not computed[root]
    used=set()
    todo=[root]
    while todo:
        i=todo.pop()
        if i in used:continue
        used.add(i)
        if i in chains:todo.extend(chains[i])
    order=sorted(used)
    remap={v:i for i,v in enumerate(order)}
    sources=[(v,sorted(computed[v])) for v in order if v<boundary]
    dag=[[remap[v] for v in chains[i]] for i in order if i>=boundary]
    stats.update(input_rows=boundary,original_learned=len(reasons),original_hints=sum(map(len,reasons)),
            used_inputs=len(sources),used_learned=len(dag),used_chain_refs=sum(map(len,dag)),
            used_resolutions=sum(len(s)-1 for s in dag), max_chain_length=max(map(len,dag)))
    return sources,dag,stats


def pack_ints(xs):
    bs=bytearray()
    for x in xs:
        while x>=128:
            bs.append((x & 127)|128);x >>= 7
        bs.append(x)
    return bs


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('original',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--no-subsumption',action='store_true')
    a=p.parse_args()
    atoms,rows,hints=read_certificate(a.original)
    src,dag,st=tighten(rows,hints, not a.no_subsumption)
    vals={'physical':atoms,'inputs':[s for _,s in src],'chains':dag}
    data=json.dumps(vals,separators=(',',':')).encode()
    a.output.write_bytes(gzip.compress(data,mtime=0))
    print(json.dumps(dict(st),sort_keys=True),flush=True)
    h=bytes().join(pack_ints([len(s),*s]) for s in dag)
    print('packed hint bytes',len(h),'gzip',len(gzip.compress(h,mtime=0)))
    print('packet original',len(data),'compressed archive',a.output.stat().st_size,'digest',hashlib.sha256(data).hexdigest())
if __name__=='__main__':main()

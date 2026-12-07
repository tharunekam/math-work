"""Trace exact adjacent-cutoff containment among the published full primorial phases."""
import hashlib
import json
import re
import sys
from collections import Counter
from pathlib import Path

def read_table(path):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == 'c615edcac626c152d17e7ab2756cce1cdaa5ed0e133f8329c64d1c3d9be00ade'
    lines = data.decode().splitlines()
    for i, header in enumerate(lines):
        match = re.fullmatch(r'n=(\d+), p_n=(\d+), omega\(n\)=(\d+), n_seq=(\d+)', header)
        if not match:
            continue
        n, prime, half, size = map(int,match.groups())
        primes = (2,) + tuple(map(int,lines[i+1].split()[1:]))
        assert len(primes) == n and primes[-1] == prime
        vectors = []
        for line in lines[i+2:i+2+size]:
            data = line.split('*')[1].split() if '*' in line else line.split()[2:]
            vectors.append((1,)+tuple(2*int(a)%p for p,a in zip(primes[1:],data,strict=True)))
        assert len(set(vectors)) == size
        yield primes, 2*half+1, vectors

def census(path):
    rows = []
    best = []
    previous = None
    for primes,H,vectors in read_table(path):
        if previous is not None:
            ps,old,phases,depth = previous
            assert primes[:-1] == ps
            ids = {v:i for i,v in enumerate(phases)}
            patterns,sizes,deficits,parent_degs = Counter(),Counter(),Counter(),Counter()
            span_depths = []
            edges = []
            independent = []
            for child,v in enumerate(vectors):
                survivors = bytearray([1])*(H+2)
                for p,a in zip(ps,v[:-1],strict=True):
                    survivors[a::p] = bytes(len(survivors[a::p]))
                points = [z for z,b in enumerate(survivors) if b]
                assert points[0] == 0 and points[-1] == H+1
                assert all(z%primes[-1]==v[-1] for z in points[1:-1])
                parts = tuple(b-a for a,b in zip(points,points[1:]))
                assert max(parts) <= old + 1
                patterns[parts]+=1
                parents = []
                for start,length in zip(points,parts):
                    if length != old+1:continue
                    parent = ids[tuple((a-start)%p for a,p in zip(v,ps))]
                    parents.append(parent)
                    edges.append((parent+1,child+1,start))
                    parent_degs[parent]+=1
                if not parents: independent.append(child+1)
                sizes[len(parents)]+=1
                deficits[old+1-max(parts)]+=1
                span_depths.append(max([depth[p]+1 for p in parents],default=0))
            best.extend((d,primes[-1],i+1)for i,d in enumerate(span_depths))
            rows.append(dict(prime=primes[-1],old_prime=ps[-1],width=H+1,old_width=old+1,
                children=len(vectors),actual_ancestry_edges=len(edges),parents_extending=len(parent_degs),
                children_without_parent=len(independent),parent_count_histogram=dict(sorted(sizes.items())),
                largest_gap_deficit_histogram=dict(sorted(deficits.items())),
                longest_chain_ending_here=max(span_depths),partition_count=len(patterns),
                first_partition_example={'parts':next(iter(patterns)),'count':next(iter(patterns.values()))},
                ancestry_edges=edges))
        else:
            span_depths=[0]*len(vectors)
        previous = primes,H,vectors,span_depths
    return dict(conventions='Ordered input phases, one-based input row indices and zero-based old-gap left endpoint. Chains are counted in adjacent-prime transitions.',table='https://arxiv.org/src/1611.03310v2/anc/remainders.txt',
        table_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),cutoffs=1+len(rows),nested_edges=sum(r['actual_ancestry_edges']for r in rows),
        transition_count_with_an_edge=sum(r['actual_ancestry_edges']>0 for r in rows),max_chain=max(best),transitions=rows)
if __name__=='__main__':
    print(json.dumps(census(Path(sys.argv[1])),separators=(',',':')))

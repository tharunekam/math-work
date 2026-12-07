"""Replay the promised positive witness using only arithmetic division and the twelve supplied tuples."""
import contextlib
import hashlib
import io
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

folder=Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):
    import replay
src=(folder/'Decidable103.lean').read_bytes()
family={key:value for key,value in replay.family.items()}
divisors=[3,5,7,11,13,17,19,23,31]
assert ('divisorBank : List ℕ := ['+','.join(map(str,divisors))+']').encode() in src
def composite(q):
    return any(1<d<q and not q%d for d in divisors)
records=[]; all_edges=[];needs=set()
for ix,(l,b,c,D,xs,z,H,e,rate,w,default) in enumerate(replay.meta):
    prices={f:w.get(f,default) for f in xs}
    n={'mersenne_obligations':0,'special_residues_ruled_out':0,
       'price_either_priced_or_factored':0,'edge_either_present_or_factored':0,'nontrivial_price_factors':0,
       'nontrivial_edge_factors':0,'successors':[]}
    for k in range(e):
        q=(1<<k)-1
        assert q<z or q in (23,137,547) or composite(q)
        if q>=z and q not in (23,137,547):needs.add(q)
        n['mersenne_obligations']+=1
    for size in range(len(xs)+1):
        for U in itertools.combinations(xs,size):
            product=math.prod(U)
            for j in range(c+2):
                q=2*3**j*product-1
                if 1<=j and min(b+1,z)<=q<=max(z-1,H):
                    assert q%2097152!=1
                    n['special_residues_ruled_out']+=1
                if j>c:continue
                for k in range(1,(H+1).bit_length()):
                    q=(1<<k)*3**j*product-1
                    if not z<=q<=H or not(j or U):continue
                    paid=Fraction(2,q-1)<=j*rate+sum(prices[f] for f in U)
                    assert paid or composite(q)
                    if not paid:
                        needs.add(q)
                        n['nontrivial_price_factors']+=1
                    n['price_either_priced_or_factored']+=1
                for k in range(1,(z+1).bit_length()):
                    q=(1<<k)*3**j*product-1
                    if not b<q<z or q in (23,137,547):continue
                    child=(l,q,c-j,D*(1<<k),tuple(sorted((set(xs)-set(U))|{q})))
                    if child in family:
                        all_edges.append((ix,family[child]))
                        n['successors'].append(family[child])
                    else:
                        assert composite(q)
                        needs.add(q);n['nontrivial_edge_factors']+=1
                    n['edge_either_present_or_factored']+=1
    records.append(n)
assert len(all_edges)==11 and sorted(v for _,v in all_edges)==list(range(1,12))
bank=json.loads((folder/'divisor-slices.json').read_text())
assert needs==set(bank['distinct_composites'])
out={'source_blob':hashlib.sha1(f'blob {len(src)}\0'.encode()+src).hexdigest(),'source_sha256':hashlib.sha256(src).hexdigest(),
     'rows':records,'requires_factor':sorted(needs),'minimal_cardinality':len(divisors),'witness_divisors':divisors,
     'pairwise_coprime_lower_witness':bank['pairwise_coprime_obligations'],'edges':all_edges,
     'scope':'All shortened Mersenne, exceptional, price and successor implications, directly evaluated without a primality oracle.'}
(folder/'factor-arithmetic.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:sum(r[k] for r in records) for k in records[0] if k!='successors'},len(needs),len(all_edges))


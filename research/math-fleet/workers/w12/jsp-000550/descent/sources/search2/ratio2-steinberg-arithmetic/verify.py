"""Exact Steinberg projector, residue-character and singleton-valuation checks."""
from collections import Counter
from functools import reduce
from itertools import combinations,permutations
from operator import xor
from pathlib import Path
import json

BASE=Path(__file__).resolve().parent

def records(name):
    return [json.loads(line) for line in (BASE/name).read_text().splitlines()]

def cycle_type(p):
    unseen=set(range(len(p)))
    sizes=[]
    while unseen:
        a=next(iter(unseen));k=0
        while a in unseen:
            unseen.remove(a);k+=1;a=p[a]
        sizes.append(k)
    return tuple(sorted(sizes))

def action_table():
    pair=list(combinations(range(6),2))
    match=sorted(m for m in combinations(pair,3) if len(set(sum(m,())))==6)
    pent=sorted(m for m in combinations(range(15),5) if len({p for i in m for p in match[i]})==15)
    marks=[(m,p) for m in match for p in m]
    e=[0]*36;actions={};mkcols=[0]*45;marked=[]
    for g in permutations(range(6)):
        pi=lambda p:tuple(sorted(g[j] for j in p))
        mi=[match.index(tuple(sorted(pi(p) for p in m))) for m in match]
        oi=[pent.index(tuple(sorted(mi[i] for i in v))) for v in pent]
        f=[6*g[i]+oi[j] for i in range(6) for j in range(6)]
        h=[marks.index((match[mi[match.index(m)]],pi(p))) for m,p in marks]
        marked.append(h)
        typ=cycle_type(g);orders=(cycle_type(h),cycle_type(f))
        assert typ not in actions or actions[typ]==orders
        actions[typ]=orders
        if typ==(1,5):
            for i,j in enumerate(f):e[i]^=1<<j
            for i,j in enumerate(h):mkcols[i]^=1<<j
    assert all(v.bit_count()==20 for v in e)
    assert all(reduce(xor,(e[i] for i in range(36) if v>>i&1),0)==v for v in e)
    return e,actions,mkcols,marked

def mask_basis(vectors):
    basis={}
    for v in vectors:
        while v and v.bit_length() in basis:v^=basis[v.bit_length()]
        if v:basis[v.bit_length()]=v
    return list(basis.values())

def project(mask,cols):
    return reduce(xor,(v for i,v in enumerate(cols) if mask>>i&1),0)

def principal_checks():
    e,acts,mkcols,marked=action_table()
    assert len(mask_basis(e))==16
    split=records('split.jsonl');rows=records('principals.jsonl')
    qcount=Counter();freq=Counter(p for v,n,f in rows for p,h in f)
    pieces=[];masks=[];one=[];sunit=0
    for idx,(v,n,fac) in enumerate(rows):
        bits=0
        for j,(q,table) in enumerate(split):
            vals=[sum(a*b for a,b in zip(v,r))%q for r in table]
            if 0 in vals:
                continue  # Nonunit at this rational prime, discard the whole test place.
            raw=sum((pow(w,(q-1)//2,q)==q-1)<<i for i,w in enumerate(vals))
            value=project(raw,e)
            bits|=value<<(36*j)
            qcount[q]+=bool(value)
        if not fac:
            sunit+=1;assert not bits;continue
        assert bits
        choices=[p for p,h in fac if h==1 and freq[p]==1]
        assert choices
        p=min(choices);pieces.append((p,idx));masks.append(bits)
        if len(fac)==1 and fac[0][1]==1:one.append([p,idx])
    best=min((max(p for p,h in f),idx,f) for idx,(v,n,f) in enumerate(rows) if f)
    return {'verified_principal_elements':len(rows),'known_degree_six_S_units':sunit,
            'nonzero_projected_residues':len(masks),'distinct_singleton_valuation_witnesses':len(set(p for p,i in pieces)),
            'split_character_rank':len(mask_basis(masks)),'nonzero_counts_by_split_prime':dict(qcount),
            'single_good_prime_S_principal_ideals':len(one),'smallest_single_prime':[min(one)[0],min(one)[1]],
            'smallest_maximum_outside_S_prime':[best[0],best[1],best[2]]}

if __name__=='__main__':
    print(json.dumps(principal_checks(),sort_keys=True,indent=2))

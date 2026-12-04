"""Check the full outside-S parity graph, its Steinberg projection and a target branch."""
import json
import sys
from collections import Counter
from functools import reduce
from operator import xor
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from verify import action_table, project


def load(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def eliminate(rows):
    pivots={}
    zeros=[]
    for i,value in enumerate(rows):
        combination=1<<i
        while value and value.bit_length() in pivots:
            other,source=pivots[value.bit_length()]
            value^=other
            combination^=source
        if value:
            pivots[value.bit_length()]=(value,combination)
        else:
            zeros.append(combination)
    return pivots,zeros


def main():
    originals=load(HERE.parent/'principals.jsonl')
    rows=[['special',i,v,n,f] for i,(v,n,f) in enumerate(originals)]+load(HERE/'relations.jsonl')
    places=load(HERE/'valuation_rows.jsonl')
    orbits=dict(load(HERE/'orbit_labels.jsonl'))
    probes=load(HERE.parent/'split.jsonl')
    proj=action_table()[0]
    occurrences=Counter(p for s,i,v,n,fac in rows for p,h in fac)
    shared={p for s,i,v,n,fac in rows for p,h in fac if h>1 or occurrences[p]>1}
    assert set(orbits)==shared==set(json.loads((HERE/'shared_primes.json').read_text()))
    for masks in orbits.values():
        assert masks and reduce(xor,masks,0)==(1<<36)-1 and sum(x.bit_count() for x in masks)==36
    primes=sorted(occurrences);pos={p:i for i,p in enumerate(primes)}
    assert len(places)==len(rows)
    full=[];projected=[];all_factors=[];ideal_keys=set()
    for (s,i,v,n,fac),vals in zip(rows,places):
        reported=dict(fac);assert len(fac)==len(reported)
        norm=n
        for p in [2,3,5,509]:
            while norm%p==0:norm//=p
        totals=Counter();div={};local={}
        for p,j,f,h in vals:
            assert h>0 and (p,j) not in div and orbits[p][j-1].bit_count()==f
            div[p,j]=f,h;totals[p]+=f*h
            if h%2:local[p]=local.get(p,0)^orbits[p][j-1]
        for p,h in fac:
            factor=p**h
            assert norm%factor==0
            norm//=factor
            if p in shared:
                assert totals[p]==h
            else:
                assert h==occurrences[p]==1
                div[p,0]=(1,1)
                local[p]=1 # private prime: any singleton is a nonzero projected column
        assert norm==1 and set(totals)==set(reported)&shared
        all_factors.append(div);ideal_keys.update(div)
        projected.append(sum(project(v,proj)<<(36*pos[p]) for p,v in local.items()))
    ordered=sorted(ideal_keys)
    indexes={key:i for i,key in enumerate(ordered)}
    full=[sum(1<<indexes[key] for key,(f,h) in row.items() if h%2) for row in all_factors]
    raw_pivots,raw_zero=eliminate(full)
    e_pivots,e_zero=eliminate(projected)
    assert raw_zero==e_zero==[1<<i for i in [61,62,63,64]]
    ids=[('special',76),('descent',25),('second',7),('third',33),('fourth',56)]
    ix={(s,i):j for j,(s,i,*_) in enumerate(rows)}
    sums=Counter();sequence=[]
    for stop,mid in enumerate(ids,1):
        for key,(f,h) in all_factors[ix[mid]].items():sums[key]+=h
        odd=[[p,j,orbits[p][j-1].bit_count() if j else 1,h] for (p,j),h in sorted(sums.items()) if h%2]
        weights={}
        for q,tab in probes:
            raw=0
            for loc in ids[:stop]:
                v=rows[ix[loc]][2]
                vals=[sum(a*b for a,b in zip(v,r))%q for r in tab]
                if 0 in vals:break
                raw^=sum((pow(a,(q-1)//2,q)==q-1)<<j for j,a in enumerate(vals))
            else:weights[q]=project(raw,proj).bit_count()
        assert any(weights.values())
        sequence.append({'element':mid,'odd_outside_S_valuations':odd,'projected_residue_weights':weights})
    return {'principal_elements':len(rows),'shared_or_repeated_primes':len(shared),
            'private_primes':len(primes)-len(shared),'raw_parity_rank':len(raw_pivots),
            'projected_parity_rank':len(e_pivots),'kernel_indices':[61,62,63,64],
            'ranks_supported_below_cutoff':{p:sum(primes[(key-1)//36]<=p for key in e_pivots)
                                            for p in [1,1000,1061,1283,2000,5000,10000]},
            'targeted_branch':sequence}

if __name__=='__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))

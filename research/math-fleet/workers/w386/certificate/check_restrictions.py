"""Interpret each fifteen-point coloring directly using the canonical packet and joined definitions."""
from itertools import combinations
import json
from central_search import HERE, SPLIT, formula


def verify(case, omitted, bits):
    units,v,_,_=formula(SPLIT,case)
    code=bin(int(bits,16))[3:]
    assert len(code)==len(v)
    g={tuple(w[1:]):code[k]=='1' for k,w in enumerate(v) if w[0]=='color'}
    V=tuple(i for i in range(16) if i!=omitted)
    fixed=[(a,b,c) for a,b,c,t in units if omitted not in (a,b,c)]
    assert all(g[a,b,c]==t for a,b,c,t in units if omitted not in (a,b,c))
    for q in combinations(V,4):
        word=[g[x] for x in combinations(q,3)]
        assert sum(a!=b for a,b in zip(word,word[1:]))<=1
    def mono(s,t):
        return all(g[q]==t for q in combinations(s,3))
    cap=next((s for s in combinations(V,5) if mono(s,False)),None)
    assert not any(mono(s,True) for s in combinations(V,5))
    assert not any(mono(s,False) for s in combinations(V,6))
    ends={k:set() for k in [(4,False),(4,True),(5,False),(3,True)]}
    for (size,color),pairs in ends.items():
        for s in combinations(V,size):
            if all(g[a,b,c]==color for a,b,c in zip(s,s[1:],s[2:])):
                pairs.add((s[0],s[-1]))
    assert ends[4,False].isdisjoint(ends[4,True])
    assert ends[5,False].isdisjoint(ends[3,True])
    return dict(case=case,omitted=omitted,surviving_fixed=len(fixed),
                negative_five_witness=cap,endpoint_set_counts=[len(e) for e in ends.values()])


if __name__=='__main__':
    source=json.loads((HERE/'vertex-restrictions.json').read_text())
    assert len(source)==48 and len({(r['case'],r['omitted']) for r in source})==48
    results=[verify(r['case'],r['omitted'],r['model_bits']) for r in source]
    (HERE/'verified-restrictions.json').write_text(json.dumps(results,indent=2)+'\n')
    print('directly checked',len(results),'negative five witnesses',sum(r['negative_five_witness'] is not None for r in results))

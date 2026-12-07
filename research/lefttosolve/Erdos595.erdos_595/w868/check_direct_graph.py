"""Check each graph witness independently and reconstruct its exact DIMACS literals."""
import argparse, hashlib, json
from collections import Counter
from itertools import combinations
from pathlib import Path


def audit(meta,cnf):
    C=meta['classes'];n=1+sum(map(len,C));V=set(range(n));rep=set(meta['representatives']);part=meta.get('partial_mask',False)
    assert len(C)==4 and sorted(v for B in C for v in B)==list(range(1,n))
    assert len(rep)==len(meta['representatives']) and rep<=V-{0} and all(rep&set(B) for B in C)
    d=meta.get('minimum_degree');assert d is None if part else d==len(rep)
    E=list(combinations(range(n),2));num={e:i+1 for i,e in enumerate(E)}
    F={e:False for B in C for e in combinations(B,2)};F.update({(0,v):True for v in rep})
    if not part:F.update({(0,v):False for v in V-{0}-rep})
    def pair(i,j):
        assert i in V and j in V and i!=j
        return min(i,j),max(i,j)
    def check_set(s,k=None):assert set(s)<=V and len(s)==len(set(s)) and (k is None or k==len(s))
    counts=Counter()
    for ix,w in enumerate(meta['rows']):
        lits=w['literals']; expected=set()
        def induced(s,positive):
            for i,j in combinations(s,2):
                e=pair(i,j);assert F.get(e) is not positive
                if e not in F:expected.add(num[e] if positive else -num[e])
        try:
            if 'degree_vertex' in w:
                kind='degree';v=w['degree_vertex'];ne=w['free_neighbors'];check_set(ne);assert d is not None
                possible={x for x in V-{v} if F.get(pair(v,x)) is not False}
                assert len(possible-set(ne))<d
                for x in ne:
                    e=pair(v,x);assert e not in F;expected.add(num[e])
            elif 'not_clique' in w:
                kind='clique';s=w['not_clique'];check_set(s,4);induced(s,False)
            elif 'not_independent' in w:
                kind='independence';s=w['not_independent'];check_set(s);assert d is not None and len(s)*d>=20;induced(s,True)
            elif 'four_coloring' in w:
                kind='color';word=w['four_coloring'];assert len(word)==n and set(word)<=set('0123')
                for e in E:
                    if word[e[0]]==word[e[1]]:
                        assert F.get(e) is not True
                        if e not in F:expected.add(num[e])
            elif 'canonical_rows' in w:
                kind='canonical';r=w['canonical_rows'];i,j,k=r['left'],r['right'],r['pivot'];check_set([i,j,k],3)
                assert i<j and any(i in B and j in B for B in C) and ((i in rep)==(j in rep))
                pre=dict(r['prefix']);assert len(pre)==len(r['prefix']);visit=set()
                for a in range(k):
                    if a in (i,j):continue
                    x,y=pair(i,a),pair(j,a)
                    if x in F and y in F and F[x]==F[y]:continue
                    bit=pre[a];assert bit in (0,1);visit.add(a);expected.add(num[x] if bit==0 else -num[y])
                assert visit==set(pre);expected.update((num[pair(i,k)],-num[pair(j,k)]))
            else:
                kind='conditional_complement_budget' if 'conditional_complement_budget' in w else 'independent_complement_budget'
                s=w[kind];check_set(s);assert d is not None
                for i,j in combinations(s,2):
                    e=pair(i,j);assert F.get(e) is not True
                    if e not in F:
                        assert kind=='conditional_complement_budget';expected.add(num[e])
                R=[pair(i,j) for i,j in w['residual_edges']];assert len(set(R))==len(R) and len(R)+d*len(s)>28
                for e in R:
                    assert not set(s)&set(e) and F.get(e) is not False
                    if e not in F:expected.add(-num[e])
            assert len(lits)==len(set(lits)) and expected==set(lits) and all(-v not in expected for v in expected)
        except (AssertionError,KeyError):raise ValueError(f'bad graph witness {ix}: {w}') from None
        counts[kind]+=1
    data=(f'p cnf {len(E)} {len(meta["rows"])}\n'+''.join(' '.join(map(str,(*w['literals'],0)))+'\n' for w in meta['rows'])).encode()
    assert data==cnf.read_bytes() and hashlib.sha256(data).hexdigest()==meta['dimacs_sha256'] and len(E)==meta['variables']
    return counts


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('metadata',type=Path);p.add_argument('cnf',type=Path);opts=p.parse_args()
    m=json.loads(opts.metadata.read_text());print(m['case'],dict(audit(m,opts.cnf)))

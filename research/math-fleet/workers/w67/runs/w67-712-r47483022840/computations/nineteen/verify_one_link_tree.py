"""Independently verify a complete binary link tree using ordinary integers."""
import argparse
import gzip
import itertools
import json
from functools import lru_cache
from pathlib import Path

EX=[0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,275,335,405,486]
PAIRS=[(1<<a)|(1<<b) for a,b in itertools.combinations(range(18),2)]
TRIPLES=[sum(1<<i for i in e) for e in itertools.combinations(range(18),3)]

@lru_cache(None)
def removed_pairs(clauses):
    """Minimum number of missing pairs hitting each of the listed triangles."""
    if not clauses: return 0
    clause=clauses[0]
    return 1+min(removed_pairs(tuple(c for c in clauses if not (c&bit)))
                 for bit in (1<<k for k in range(clause.bit_length())) if clause&bit)

def verify(proof, expected_base, target, cap18):
    assert int(proof['old'])==expected_base and proof['target']==target and proof['cap18']==cap18
    assert type(target) is int and type(cap18) is int and cap18<=486
    triangles=[t for j,t in enumerate(TRIPLES) if expected_base>>j&1]
    local=proof.get('local_table_sizes',[])
    assert local==[] or local==[4,5,6]
    @lru_cache(None)
    def inside(s):
        assert type(s) is int and 0<=s<(1<<18) and 2<=s.bit_count()<=17
        number=s.bit_count()
        contained=[t for t in triangles if t&s==t]
        bound=(cap18 if number==17 else EX[number+1])-len(contained)
        if number in local:
            pairs=[p for p in PAIRS if p&s==p]
            clauses=tuple(sorted(sum(1<<j for j,p in enumerate(pairs) if p&t==p) for t in contained))
            bound=min(bound,len(pairs)-removed_pairs(clauses))
        return bound
    if 'link' in proof:
        indices=proof['link']; assert len(indices)==len(set(indices))==target and all(0<=i<153 for i in indices)
        forbidden_pairs=set(PAIRS[j] for j in indices)
        assert all(any(e not in forbidden_pairs for e in PAIRS if e&t==e) for t in triangles)
        all_edges=set(triangles)|{(1<<18)|p for p in forbidden_pairs}
        for four in itertools.combinations(range(19),4):
            assert any(sum(1<<v for v in t) not in all_edges for t in itertools.combinations(four,3))
        assert max(sum(not (t>>v&1) for t in all_edges) for v in range(19))<=cap18
        return {'witness':True,'edges':len(all_edges)}
    nodes=proof['nodes'];den=proof['denominator'];assert type(den) is int and den>0
    visited=set();duals=0;minimum_slack=None
    stack=[(0,frozenset(),frozenset())]
    while stack:
        i,yes,no=stack.pop()
        assert type(i) is int and 0<=i<len(nodes) and i not in visited and not yes&no
        visited.add(i); node=nodes[i];remaining=[j for j in range(153) if j not in (yes|no)]
        def allowance(s):return inside(s)-sum(PAIRS[j]&s==PAIRS[j] for j in yes)
        if set(node)=={'pair','absent','present'}:
            p=node['pair'];assert type(p) is int and p in remaining
            assert i<node['absent']<len(nodes) and i<node['present']<len(nodes)
            stack.extend([(node['absent'],yes,no|{p}),(node['present'],yes|{p},no)])
        elif set(node)=={'overfull'}:assert allowance(node['overfull'])<0
        elif set(node)=={'remaining'}:assert node['remaining'] is True and len(yes)+len(remaining)<target
        else:
            assert set(node)=={'dual','cost'}
            coeff=[0]*len(remaining);cost=0;rowset=set()
            for s,w in node['dual']:
                assert s not in rowset and type(w) is int and w>0
                rowset.add(s);cost+=w*allowance(s)
                for k,j in enumerate(remaining):
                    if PAIRS[j]&s==PAIRS[j]:coeff[k]+=w
            cost+=sum(max(0,den-x) for x in coeff)
            assert cost==node['cost'] and cost+den*len(yes)<den*target
            slack=den*target-cost-den*len(yes)
            minimum_slack=slack if minimum_slack is None else min(minimum_slack,slack)
            duals+=1
    assert len(visited)==len(nodes)
    return {'witness':False,'nodes':len(nodes),'dual_leaves':duals,'minimum_slack':minimum_slack}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('catalogue',type=Path);p.add_argument('files',nargs='+',type=Path)
    p.add_argument('--target',type=int,required=True);p.add_argument('--cap18',type=int,required=True)
    a=p.parse_args()
    if a.catalogue.suffix=='.gz':
        raw=gzip.decompress(a.catalogue.read_bytes());assert len(raw)%102==0
        masks=[int.from_bytes(raw[i:i+102],'little') for i in range(0,len(raw),102)]
    else:masks=[int(t['old_mask']) for t in json.loads(a.catalogue.read_bytes())['rows']]
    seen=set()
    for path in a.files:
        doc=json.loads(gzip.decompress(path.read_bytes()));row=doc['row']
        assert type(row) is int and 0<=row<len(masks) and row not in seen;seen.add(row)
        print(json.dumps(dict(row=row,**verify(doc,masks[row],a.target,a.cap18))),flush=True)

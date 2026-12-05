"""Replay the remaining five-color cones using integer arithmetic and the original frontier."""
from functools import cache
from itertools import combinations_with_replacement, permutations
from math import gcd
from pathlib import Path
import argparse, hashlib, json

def load_json(path):
    return json.loads(path.read_bytes())

def replay(frontier, certificate):
    assert certificate['schema']=='five-color-supplement-v1'
    expected={tuple(row) for row in frontier['unresolved']}
    triple_words=[w for w in combinations_with_replacement(range(5),3) if w[0]<w[2]]
    assert len(triple_words)==30
    coeffs=list(combinations_with_replacement(range(5),3))
    seen=set();nodes=leaves=maximum_depth=0
    for code,mask,root in certificate['rows']:
        assert (code,mask) in expected and (code,mask) not in seen
        seen.add((code,mask))
        edges=[w for i,w in enumerate(triple_words) if mask>>i&1]
        oriented=[v for w in edges for v in sorted(set(permutations(w)))]
        @cache
        def coefficient(a,b,c):
            return 5*sum(a)*sum(b)*sum(c)-9*sum(a[i]*b[j]*c[k] for i,j,k in oriented)
        def walk(rays,tree,depth):
            nonlocal nodes,leaves,maximum_depth
            nodes+=1;maximum_depth=max(maximum_depth,depth)
            if tree==0:
                for i,j,k in coeffs:
                    assert coefficient(rays[i],rays[j],rays[k])>=0,(code,mask,i,j,k)
                leaves+=1
                return
            assert isinstance(tree,list) and len(tree)==5
            p,q,plane,left,right=tree
            assert type(p) is int and type(q) is int and 0<=p<q<5
            u,v=rays[p],rays[q]
            if plane is None:
                A,B=sum(v),sum(u)
            else:
                assert len(plane)==5 and all(type(x) is int and -1<=x<=1 for x in plane)
                A=sum(x*y for x,y in zip(plane,v));B=-sum(x*y for x,y in zip(plane,u))
                assert A*B>0
                A,B=abs(A),abs(B)
            g=[A*x+B*y for x,y in zip(u,v)];d=gcd(*g)
            w=tuple(x//d for x in g)
            l=list(rays);r=list(rays);l[p]=w;r[q]=w
            walk(l,left,depth+1);walk(r,right,depth+1)
        walk([tuple(int(i<=j) for i in range(5)) for j in range(5)],root,0)
        coefficient.cache_clear()
    assert expected==seen
    counts=frontier['counts']
    assert frontier['complete_domain'] and frontier['arc_assignments']==3**10
    assert counts['certified']+len(seen)==counts['maximal']
    # Balanced three-color cyclic weights realize equality with two zero weights.
    cyclic={(0,0,1),(1,1,2),(0,2,2),(0,1,2)}
    from itertools import combinations
    assert all(not set(combinations(q,3))<=cyclic for q in combinations_with_replacement(range(5),4))
    numerator=sum(len(set(permutations(w))) for w in cyclic)
    assert numerator*9==5*27
    return {'legal_templates':counts['legal'],'maximal_ordinary_completions':counts['maximal'],
            'first_certified':counts['certified'],'first_nodes':counts['nodes'],
            'supplement_certified':len(seen),'supplement_nodes':nodes,'supplement_leaves':leaves,
            'supplement_max_depth':maximum_depth,'all_certified':True,'attained':'5/9'}

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    for name in ['frontier','certificate','receipt']:parser.add_argument(name,type=Path)
    a=parser.parse_args()
    verdict=replay(load_json(a.frontier),load_json(a.certificate))
    verdict['frontier_sha256']=hashlib.sha256(a.frontier.read_bytes()).hexdigest()
    verdict['certificate_sha256']=hashlib.sha256(a.certificate.read_bytes()).hexdigest()
    a.receipt.write_text(json.dumps(verdict,indent=2)+'\n')
    print(json.dumps(verdict))

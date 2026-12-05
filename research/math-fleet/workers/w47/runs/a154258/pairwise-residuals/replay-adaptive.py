"""Independently certify each branch, find the sharp threshold, and verify all smaller positive cases."""
from argparse import ArgumentParser
from functools import cache
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import gcd,isqrt
from pathlib import Path
import json
from find import catalogue,find_clique

def replay(source,output):
    data=json.loads(source.read_text())
    k=data['k'];bound=max(int(x) for x in data['shifts'])
    cat=catalogue(bound)
    fib=[0,1]
    for _ in range(max(max(st) for st in data['shifts'].values())):fib.append(fib[-1]+fib[-2])
    for shift,(s,t) in data['shifts'].items():
        assert s>=2 and t>=2 and (fib[s]%2==1 or fib[t]%2==1) and fib[s]+fib[t]**2==int(shift)
    @cache
    def oddprimefactors(d):
        assert d>0
        return tuple(p for p in range(3,d+1,2) if d%p==0 and all(p%j for j in range(2,isqrt(p)+1)))
    rows=[]
    for parity,(nodes,root) in enumerate(zip(data['nodes'],data['root'],strict=True)):
        visited=set();totals=Counter()
        def visit(i,state):
            key=(i,tuple(sorted(state.items())))
            if key in visited:return
            visited.add(key)
            row=nodes[i];xs=row['shifts']
            assert len(set(xs))==len(xs)==k and all(str(x) in data['shifts'] and (1+x)%2==parity for x in xs)
            required=set()
            for x,y in combinations(xs,2):
                for p in oddprimefactors(abs(x-y)):
                    r=x%p
                    if p in state:assert state[p]!=r
                    else:required.add((p,r))
            edges=row['exceptions']
            assert required=={(p,r) for p,r,t in edges} and len(edges)==len(required)
            totals['branches']+=len(edges);totals['pair_checks']+=k*(k-1)//2
            for p,r,t in edges:
                assert 0<=t<i and p not in state
                visit(t,{**state,p:r})
        visit(root,{})
        assert len({i for i,_ in visited})==len(nodes)
        rows.append(dict(parity=parity,nodes=len(nodes),contexts=len(visited),**totals))
    witnesses={};missing=[]
    for n in range(5,bound+3):
        xs=sorted(x for x in cat if x<=n-3 and (n-x)%2)
        graph=[sum(1<<j for j,y in enumerate(xs) if j!=i and gcd(n-x,n-y)==1) for i,x in enumerate(xs)]
        picked=find_clique(graph,(1<<len(xs))-1,k)
        if picked is None:
            missing.append(n)
        else:
            shifts=[xs[j] for j in picked]
            assert all(gcd(n-x,n-y)==1 for x,y in combinations(shifts,2))
            witnesses[str(n)]=[cat[x] for x in shifts]
    # Recheck the final obstruction by exhaustive k-subsets using the original allowed s,t indices.
    last=max(missing);f=[0,1]
    while f[-1]<last:f.append(f[-1]+f[-2])
    rs=sorted({last-(u+v*v) for u in f[2:] for v in f[2:] if (u%2 or v%2) and last-u-v*v>=3 and (last-u-v*v)%2})
    assert not any(all(gcd(a,b)==1 for a,b in combinations(c,2)) for c in combinations(rs,k))
    stats=dict(certificate_sha256=sha256(source.read_bytes()).hexdigest(),pairwise_coprime_odd_residuals=k,
               largest_shift=bound,tree_threshold=bound+3,parities=rows,sharp_input_threshold=last+1,
               last_failure=last,last_failure_residuals=rs,small_failures=missing,small_witness_count=len(witnesses))
    output.write_text(json.dumps(dict(summary=stats,witnesses=witnesses),separators=(',',':'))+'\n')
    print(json.dumps(stats))
if __name__=='__main__':
    a=ArgumentParser(description=__doc__)
    a.add_argument('certificate',type=Path);a.add_argument('output',type=Path)
    a=a.parse_args();replay(a.certificate,a.output)

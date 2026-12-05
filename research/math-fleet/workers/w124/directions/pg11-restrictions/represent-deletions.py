"""Search for largest representable induced restrictions of the two catalogued STS(13)s."""
from itertools import combinations
from pathlib import Path
from represent import catalog,plane
import json,sys

def solve(design,points,pg):
    pts,lines,framepts=pg
    triples={frozenset(t) for t in design}
    frame=next(r for r in combinations(points,4) if not any(frozenset(t) in triples for t in combinations(r,3)))
    mapping=dict(zip(frame,framepts))
    third={tuple(sorted(pair)):next(p for p in t if p not in pair) for t in design for pair in combinations(t,2)}
    nodes=0
    def visit(free):
        nonlocal nodes
        nodes+=1
        if len(mapping)==len(points):return dict(mapping)
        domains={k:free for k in points if k not in mapping}
        for x,y in combinations(mapping,2):
            l=lines[mapping[x]][mapping[y]]
            z=third[tuple(sorted((x,y)))]
            for k in domains:domains[k]&=l if z==k else ~l
        k=min(domains,key=lambda x:domains[x].bit_count())
        domain=domains[k]
        while domain:
            b=domain&-domain;domain^=b;mapping[k]=b.bit_length()-1
            sol=visit(free^b);del mapping[k]
            if sol is not None:return sol
        return None
    sol=visit(((1<<len(pts))-1)^sum(1<<i for i in framepts))
    return sol,nodes

if __name__=='__main__':
    pg=plane(11);results=[]
    designs=catalog(Path(sys.argv[1]));U=range(13)
    for index,t in enumerate(designs):
        census=[]
        for dropped in range(4):
            success=[];total=0
            for D in combinations(U,dropped):
                S=sorted(set(U)-set(D));assignment,n=solve(t,S,pg);total+=n
                if assignment is not None:success.append((D,{p:pg[0][q] for p,q in assignment.items()}))
            census.append(dict(dropped_count=dropped,options=len(list(combinations(U,dropped))),soluble=len(success),nodes=total))
            if success:break
        results.append(dict(design=index,census=census,witness=success[0] if success else None,all_maximal_witnesses=success))
    print(json.dumps(results,indent=2))

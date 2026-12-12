import random, json, sys, hashlib
from pathlib import Path
from importlib.machinery import SourceFileLoader
base_path=Path(__file__).with_name('joint-cover-check.py')
if not base_path.exists(): base_path=Path(__file__).with_name('w57-joint-cover-check.py')
base=SourceFileLoader('base',str(base_path)).load_module()

def decision(n,m,adj,diam):
    nu,_,_=base.match(n,m,adj,set()); g=m-nu; nodes=0
    def visit(T):
        nonlocal nodes
        nodes+=1
        r,za,zq=base.match(n,m,adj,T)
        assert r==nu
        edge=next(((a,b) for a,b in diam if a in za and b in za),None)
        if edge is None:
            assert len(za)+m-len(zq)>=n
            return True
        if len(T)==g: return False
        a,b=edge
        return visit(T|{a}) or visit(T|{b})
    ok=visit(set())
    assert nodes<=2**(g+1)-1
    return ok,nodes,g

def main():
    rng=random.Random(57121212); cases=0; nodes=0; maxnodes=0; yes=0; subsets=0; maxg=0
    for n in range(2,10):
        for m in range(0,9):
            for _ in range(45):
                adj=[{q for q in range(m) if rng.randrange(5)==0} for a in range(n)]
                diam=[(a,b) for a in range(n) for b in range(a+1,n) if rng.randrange(5)==0] or [(0,1)]
                brute=False
                for olds in base.subsets(range(n)):
                    if any(a in olds and b in olds for a,b in diam): continue
                    subsets+=1
                    new=set(range(m))-set().union(*(adj[a] for a in olds))
                    brute |= len(olds)+len(new)>=n
                ok,ct,g=decision(n,m,adj,diam)
                assert ok==brute
                cases+=1; nodes+=ct; maxnodes=max(maxnodes,ct); yes+=ok; maxg=max(maxg,g)
    out=dict(python=sys.version,seed=57121212,cases=cases,explicit_old_subsets=subsets,visited_nodes=nodes,max_nodes=maxnodes,max_g=maxg,improving_cases=yes,nonimproving_cases=cases-yes,discrepancies=0,source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),base_sha256=hashlib.sha256(Path(base.__file__).read_bytes()).hexdigest(),exit_code=0)
    print(json.dumps(out,indent=2))
if __name__=='__main__': main()

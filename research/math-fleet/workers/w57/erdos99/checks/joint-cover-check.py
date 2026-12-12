import itertools, random, json, hashlib, sys
from pathlib import Path

def match(n,m,adj,deleted):
    mate=[-1]*m
    def aug(a,seen):
        for q in adj[a]:
            if q in seen: continue
            seen.add(q)
            if mate[q]<0 or aug(mate[q],seen):
                mate[q]=a; return True
        return False
    for a in range(n):
        if a not in deleted: aug(a,set())
    back={a:q for q,a in enumerate(mate) if a>=0}
    za=set(range(n))-deleted-set(back); zq=set(); stack=list(za)
    while stack:
        a=stack.pop()
        for q in adj[a]:
            if back.get(a)==q or q in zq: continue
            zq.add(q)
            assert mate[q]>=0
            if mate[q] not in za:
                za.add(mate[q]); stack.append(mate[q])
    return len(back),za,zq

def subsets(x):
    x=list(x)
    for k in range(len(x)+1):
        for s in itertools.combinations(x,k): yield set(s)

def check(n,m,adj,diam):
    nu,_,_=match(n,m,adj,set()); g=m-nu
    brute=False; ct=0; max_size=0
    for olds in subsets(range(n)):
        if any(a in olds and b in olds for a,b in diam): continue
        new=set(range(m))-set().union(*(adj[a] for a in olds))
        max_size=max(max_size,len(olds)+len(new)); ct+=1
    brute=max_size>=n
    terms=set(itertools.chain.from_iterable(diam)); wit=False; wit_relaxed=False; tested=0
    for T in subsets(terms):
        if len(T)>g: continue
        r,za,zq=match(n,m,adj,T); tested+=1
        essential={a for a in range(n) if a not in T and match(n,m,adj,T|{a})[0]<r}
        assert essential==set(range(n))-T-za
        assert len(za)+m-len(zq)==n-len(T)+m-r
        assert not any(adj[a] & (set(range(m))-zq) for a in za)
        if not any(a in za and b in za for a,b in diam):
            wit_relaxed=True
            if r==nu: wit=True
    assert brute==wit==wit_relaxed, (n,m,adj,diam,g,max_size)
    return ct,tested,int(brute)

def main():
    rng=random.Random(57121211); cases=0; subs=0; tests=0; yes=0
    for n in range(2,8):
        for m in range(0,7):
            for _ in range(90):
                adj=[{q for q in range(m) if rng.randrange(4)==0} for a in range(n)]
                diam=[(a,b) for a in range(n) for b in range(a+1,n) if rng.randrange(4)==0]
                if not diam: diam=[(0,1)]
                s,t,y=check(n,m,adj,diam); cases+=1; subs+=s; tests+=t; yes+=y
    example=check(5,3,[{0},set(),{0},set(),{1,2}],[(0,1),(2,3)])
    assert example[2]==1
    receipt=dict(python=sys.version,seed=57121211,random_cases=cases,explicit_old_subsets=subs,paid_set_tests=tests,improving_cases=yes,nonimproving_cases=cases-yes,fixed_example=example,discrepancies=0,source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),exit_code=0)
    print(json.dumps(receipt,indent=2))
if __name__=='__main__': main()

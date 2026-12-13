import itertools,json,hashlib,sys
from collections import defaultdict,deque,Counter
from independent_replay import C,mul,plus,dist
from pathlib import Path

def solve(case):
    name,slots,factors,signs,n,K,parity,badcount=case
    g=(1,0)
    for p in factors:g=mul(g,p)
    h=(g[0],-g[1]);D=slots[-1]
    def powr(z,k):
        a=(1,0)
        for _ in range(k):a=mul(a,z)
        return a
    t=powr(g,D);U=[];seen=set()
    for word in itertools.product(C[name],repeat=len(slots)-1):
        r=(0,0)
        for j,c in zip(slots[:-1],word):r=plus(r,mul(c,mul(powr(g,j),powr(h,D-j))))
        if r not in seen:seen.add(r);U.append(r)
    V=[plus(u,t) for u in U];assert len(U)==n
    req=defaultdict(list);E={};anchor=dist(U[0],V[0]);bad={anchor}
    for i,j in itertools.combinations(range(n),2):
        a=dist(U[i],U[j]);b=dist(V[i],U[j]);c=dist(U[i],V[j]);req[a].append((i,j,0))
        for z in {b,c}:
            req[z].append((i,j,1))
            if a!=z:E.setdefault(tuple(sorted((a,z))),(i,j,a,z))
    for L,edges in req.items():
        if L==anchor or len(edges)<2:continue
        adj=defaultdict(list)
        for i,j,r in edges:adj[i].append((j,r));adj[j].append((i,r))
        assigned={};consistent=True
        for i in adj:
            if i in assigned:continue
            assigned[i]=0;q=deque([i])
            while q:
                u=q.popleft()
                for v,r in adj[u]:
                    w=assigned[u]^r
                    if v not in assigned:assigned[v]=w;q.append(v)
                    elif assigned[v]!=w:consistent=False
        if not consistent:bad.add(L)
    assert len(bad)==badcount
    E={e:w for e,w in E.items() if not bad.intersection(e)}
    deg=Counter(x for e in E for x in e);used=set();match=[]
    for e in sorted(E,key=lambda e:(deg[e[0]]+deg[e[1]],max(deg[e[0]],deg[e[1]]),e)):
        if not used.intersection(e):used.update(e);match.append(E[e])
    # Independent direct check of the packed constraints and distinct labels.
    labels=set()
    for i,j,a,z in match:
        assert a==dist(U[i],U[j]) and z in (dist(V[i],U[j]),dist(U[i],V[j]))
        assert a!=z and not (bad|labels).intersection((a,z));labels.update((a,z))
    assert len(bad)+len(match)<=K
    return dict(name=name,n=n,slots=slots,factors=factors,unavoidable=len(bad),matching=len(match),lower=len(bad)+len(match),greedy_upper=K,witnesses=match)
if __name__=='__main__':
    results=[solve(c) for c in json.loads(Path('paired-input.json').read_text())]
    if '--full' not in sys.argv:
        for r in results:r['witness_sha256']=hashlib.sha256(json.dumps(r.pop('witnesses'),separators=(',',':')).encode()).hexdigest()
    print(json.dumps(results,separators=(',',':')))

import itertools, json, math, sys
from collections import Counter, defaultdict, deque

C = {'full': [(0,0),(1,0),(0,1),(1,1),(-1,0)],
     'redundant': [(0,0),(1,0),(0,1),(2,-1),(2,1)],
     'overfull': [(0,0),(1,0),(-1,0),(0,1),(0,-1),(2,-1),(2,1)],
     'triangle': [(0,0),(1,0),(0,1)]}
def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def plus(a,b): return a[0]+b[0],a[1]+b[1]
def norm(a): return a[0]**2+a[1]**2
def dist(a,b): return (a[0]-b[0])**2+(a[1]-b[1])**2

def palette(A,B):
    labels=set(); max_a=0; min_a=len(B); col=[Counter() for _ in B]
    for a in A:
        row=Counter()
        for j,b in enumerate(B):
            d=dist(a,b); assert d>0
            row[d]+=1; col[j][d]+=1
        labels.update(row); max_a=max(max_a,max(row.values())); min_a=min(min_a,len(row))
    return [len(labels),math.gcd(*labels),max_a,max(max(r.values()) for r in col),min_a,min(map(len,col))]

def unavoidable(U,V):
    n=len(U); req=defaultdict(list)
    for i,j in itertools.combinations(range(n),2):
        a=dist(U[i],U[j]); b=dist(U[i],V[j]); c=dist(V[i],U[j])
        req[a].append((i,j,0)); req[b].append((i,j,1))
        if c!=b: req[c].append((i,j,1))
    anchor=dist(U[0],V[0]); bad={anchor}
    # Independent signed BFS, rather than the optimizer's parity union-find.
    for L,edges in req.items():
        if len(edges)<2 or L==anchor: continue
        adj=defaultdict(list)
        for i,j,r in edges: adj[i].append((j,r)); adj[j].append((i,r))
        assigned={}
        for i in adj:
            if i in assigned: continue
            assigned[i]=0; q=deque([i])
            while q:
                u=q.popleft()
                for v,r in adj[u]:
                    want=assigned[u]^r
                    if v not in assigned: assigned[v]=want; q.append(v)
                    elif assigned[v]!=want: bad.add(L)
    return len(bad)

def replay(case):
    name,slots,factors,signs,n,expected_k,expected_parity,expected_bad=case
    g=(1,0)
    for x in factors: g=mul(g,x)
    h=(g[0],-g[1]); D=slots[-1]; power_h=[(1,0)]; t=(1,0)
    for _ in range(D): power_h.append(mul(power_h[-1],h)); t=mul(t,g)
    U=[]; parity=[]; seen=set()
    for word in itertools.product(range(len(C[name])),repeat=len(slots)-1):
        coeff=dict(zip(slots[:-1],(C[name][i] for i in word)))
        # Descending homogeneous Horner, not slotwise powers as in JS.
        r=(0,0)
        for j in range(D,-1,-1): r=plus(mul(g,r),mul(coeff.get(j,(0,0)),power_h[D-j]))
        if r not in seen: seen.add(r); U.append(r); parity.append(sum(i!=0 for i in word)%2)
    V=[plus(u,t) for u in U]; assert len(U)==n and len(set(U+V))==2*n
    def oriented(s):
        A=[v if x else u for u,v,x in zip(U,V,s)]
        B=[u if x else v for u,v,x in zip(U,V,s)]
        return palette(A,B)
    best=oriented(list(map(int,signs))); base=oriented(parity); bad=unavoidable(U,V)
    assert (best[0],base[0],bad)==(expected_k,expected_parity,expected_bad),(name,slots,best,base,bad)
    assert best[1]==1 and max(map(norm,U+V))<norm(g)**(2*D)
    return [n,*best,*base,bad]

def main():
    raw=json.load(open(sys.argv[1]))
    if isinstance(raw,dict):
        raw=[[x['name'],x['slots'],x['factors'],x['signs'],x['n'],x['optimizedK'],x['parityK'],x['unavoidable']] for x in raw['results']]
    results=[replay(c) for c in raw]
    print(json.dumps({'cases':len(results),'edges_per_orientation':sum(x[0]**2 for x in results),'results':results},separators=(',',':')))
if __name__=='__main__': main()

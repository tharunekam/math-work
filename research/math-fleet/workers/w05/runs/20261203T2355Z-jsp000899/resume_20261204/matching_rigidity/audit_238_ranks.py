"""Independent enumeration, arc descriptors and rank closure for 2+3+8."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import audit_229_ranks as closure

N=13
def chord(a,b):
    q=(b-a)%N
    return (a,q) if q<=6 else (b,N-q)
def incidence(J,K):
    edges={tuple(sorted((i,(i+5)%N))) for i in set(J)-set(K)}
    edges.update(tuple(sorted((i,(i+6)%N))) for i in range(N) if (i+7)%N not in J)
    neighbors=[[] for _ in range(N)]
    for u,v in edges:
        neighbors[u].append(v);neighbors[v].append(u)
    for u,ns in enumerate(neighbors):
        ns.sort(key=lambda v:(v-u)%N)
    return edges,neighbors
def keys():
    out=set()
    for mask in range(1<<N):
        J=frozenset(i for i in range(N) if mask>>i&1)
        if any((i-6)%N in J for i in J):continue
        for K in combinations(J,3):
            E,adj=incidence(J,K)
            pending=set(range(N));sizes=[]
            while pending:
                q=[pending.pop()]
                for u in q:
                    for v in adj[u]:
                        if v in pending:pending.remove(v);q.append(v)
                sizes.append(len(q))
            if sorted(sizes)!=[2,3,8]:continue
            def mapped(seq,s,d):return tuple(sorted((s*i+d)%N for i in seq))
            out.add(min((mapped(J,s,d),mapped(K,s,d)) for s in [-1,1] for d in range(N)))
    return sorted(out)
def geometry(J,K):
    E,ns=incidence(J,K)
    parent={}
    arcs={}
    As=[];Fs=[];Gs=[]
    for c,fan in enumerate(ns):
        for p in range(len(fan)-1):
            u,v=fan[p:p+2]
            assert v==(u+1)%N and u not in parent
            parent[u]=c
        for p,h in combinations(range(len(fan)),2):
            u,v=fan[p],fan[h]
            sched=tuple(fan[p:h])
            arcs[c,u,v]=arcs[c,v,u]=sched
            As.append((chord(u,v),sched))
        for u in fan:arcs[c,u,u]=()
    for i in range(N):
        a=(i-1)%N
        if a in parent and i in parent:
            Fs.append((chord(a,(i+1)%N),a,i,arcs[i,parent[a],parent[i]]))
    for u,v in E:
        for l in ns[u]:
            for h in ns[v]:
                if l!=v and h!=u:Gs.append((chord(l,h),arcs[u,l,v],arcs[v,h,u]))
    assert len(parent)==7
    domain={}
    for i in range(N):
        for t in range(1,7):
            pair=tuple(sorted((i,(i+t)%N)))
            if pair in E:domain[i,t]=(8,8);continue
            if t==6:domain[i,t]=(7,7);continue
            upper=8
            for start in range(N):
                delta=(i-start)%N
                if delta+t<=5:
                    enclosing=8 if tuple(sorted((start,(start+5)%N))) in E else 7
                    upper=min(upper,enclosing-(5-t))
                if delta+t<=6 and tuple(sorted((start,(start+6)%N))) not in E:
                    upper=min(upper,7-(6-t))
            low=t
            if t==5 and all((i+j)%N in parent for j in range(t)):low=6
            domain[i,t]=(low,upper)
    return E,ns,parent,As,Fs,Gs,domain
def run():
    path=Path(__file__).resolve().parents[1]/'global_forcing'/'two_three_eight_ranks.txt'
    supplied={}
    for line in path.read_text().splitlines():
        tag,payload,label,data=line.split()
        if tag=='shape':
            key=tuple(map(int,payload[:-1].split(','))),tuple(i for i in range(N) if int(data)>>i&1)
            assert key not in supplied
            supplied[key]={}
        else:
            assert tag=='word' and len(data)==156 and payload not in supplied[key]
            supplied[key][payload]=data
    kset=keys();assert set(kset)==set(supplied)
    closure.graph=geometry
    counts=Counter();initial=0
    for key in kset:
        words,total=closure.propagated(*key)
        assert words==supplied[key]
        print(key,'initial',total,'words',len(words))
        counts.update(len(set(w)-{'0'}) for w in words)
        initial+=total
    print('shapes',len(kset),'initial words',initial,'final words',sum(counts.values()),'angles',dict(sorted(counts.items())))
    assert len(kset)==13 and counts=={1:9,2:85}
if __name__=='__main__':run()

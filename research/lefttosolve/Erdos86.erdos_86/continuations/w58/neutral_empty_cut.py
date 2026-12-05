#!/usr/bin/env python3
"""Independent integer replay of neutral-soft repair and exact empty-face cost.
Edge order: direction first, then increasing endpoint with zero bit.
"""
from itertools import combinations, product
from collections import deque, Counter
import json

def cube(n):
    edges=[(x,x^(1<<i),i) for i in range(n) for x in range(1<<n) if not (x>>i&1)]
    lookup={(x,i):j for j,(x,y,i) in enumerate(edges)}
    def edge(x,i): return lookup[x&~(1<<i),i]
    faces=[]
    for i,j in combinations(range(n),2):
        for x in range(1<<n):
            if x&((1<<i)|(1<<j)): continue
            faces.append(((i,j),sum(1<<e for e in [edge(x,i),edge(x^(1<<j),i),edge(x,j),edge(x^(1<<i),j)])))
    return edges,lookup,faces

def maximum_matching(K, L):
    nbr=[[] for _ in range(K)]
    for e,(x,y,j) in L:
        if x.bit_count()%2: x,y=y,x
        nbr[x].append((y,e))
    mate={}
    def augment(x,seen):
        for y,e in nbr[x]:
            if y in seen: continue
            seen.add(y)
            if y not in mate or augment(mate[y][0],seen):
                mate[y]=(x,e); return True
        return False
    for x in range(K):
        if x.bit_count()%2==0: augment(x,set())
    return {e for x,e in mate.values()}

def maxflow(N, arcs, s, t):
    cap=[{} for _ in range(N)]
    for x,y,c in arcs:
        cap[x][y]=cap[x].get(y,0)+c
        cap[y].setdefault(x,0)
    ans=0
    while True:
        prev={s:-1}; q=deque([s])
        while q and t not in prev:
            x=q.popleft()
            for y,c in cap[x].items():
                if c>0 and y not in prev: prev[y]=x; q.append(y)
        if t not in prev: return ans
        x=t; v=10**9
        while x!=s: y=prev[x];v=min(v,cap[y][x]);x=y
        x=t
        while x!=s: y=prev[x];cap[y][x]-=v;cap[x][y]+=v;x=y
        ans+=v

def test(n,H,i,counts,flow_offsets=True):
    edges,lookup,faces=cube(n)
    K=1<<(n-1); site_edges,_,_=cube(n-1)
    def lift(x,a): return ((x>>i)<<(i+1)) | (x&((1<<i)-1)) | (a<<i)
    def hd(j): return j+(j>=i)
    cross=[lookup[lift(x,0),i] for x in range(K)]
    T=sum(1<<x for x,e in enumerate(cross) if H>>e&1)
    pairs=[(lookup[lift(x,0),hd(j)],lookup[lift(x,1),hd(j)]) for x,y,j in site_edges]
    L=[(e,site_edges[e]) for e,(a,b) in enumerate(pairs) if H>>a&1 and H>>b&1]
    Z=[(e,site_edges[e]) for e,(a,b) in enumerate(pairs) if not ((H>>a|H>>b)&1)]
    M=maximum_matching(K,L); alpha=K-len(M)
    assert T.bit_count()<=alpha
    if T.bit_count()!=alpha: return
    counts['coordinate_optimal_axes']+=1
    hfaces=[f for ij,f in faces if i not in ij]
    old_horizontal=sum((H&f)==0 for f in hfaces)
    singleton=[sum((H&f)==1<<e for f in hfaces) for e in range(len(edges))]
    restricted=[]
    for size in range(1,min(2,n-1)+1):
        for S in combinations(range(n-1),size):
            R=maximum_matching(K,[(e,v) for e,v in L if v[2] not in S]); restricted.append((R,len(M)-len(R),S))
    offsets=list(range(1<<(n-1))) if flow_offsets else [0,(1<<(n-1))-1]
    def side(e,o):
        x,y,j=site_edges[e]; return (x.bit_count()^(o>>j))&1
    weights=[{e:singleton[pairs[e][side(e,o)]] for e in M} for o in offsets]
    av={e:singleton[pairs[e][0]]+singleton[pairs[e][1]] for e in M}
    best=[10**9]*len(offsets); best_av=10**9; best_hard=10**9
    B0=sum(not(T>>x&1 or T>>y&1) for e,(x,y,j) in Z)
    for W in range(1<<K):
        D={e for e,(x,y,j) in L if W>>x&1 and W>>y&1}
        loss=alpha-W.bit_count()+len(D)
        assert loss>=0
        if loss: continue
        counts['neutral_assignments']+=1
        if D: counts['deletion_assisted_assignments']+=1
        assert D<=M
        for R,d,S in restricted:
            assert len(D-R)<=d
            assert sum(site_edges[e][2] in S for e in D)<=d
            counts['restricted_matching_checks']+=1
        B=sum(not(W>>x&1 or W>>y&1) for e,(x,y,j) in Z)
        if not D: best_hard=min(best_hard,B)
        best_av=min(best_av,2*B+sum(av[e] for e in D))
        G=H
        for x,e in enumerate(cross):
            G=(G&~(1<<e))|((W>>x&1)<<e)
        for k,o in enumerate(offsets):
            deleted=sum(1<<pairs[e][side(e,o)] for e in D)
            assert all((deleted&f).bit_count()<=1 for f in hfaces)
            J=G&~deleted
            assert J.bit_count()==H.bit_count() and all(J&f!=f for ij,f in faces)
            cost=B+sum(weights[k][e] for e in D)
            assert sum(J&f==0 for ij,f in faces)==old_horizontal+cost
            best[k]=min(best[k],cost)
            counts['actual_graph_checks']+=1
    # All neutral constraints hard; matched forward arcs and Z finite.
    def cut(weights,scale,hard=False):
        inf=1+scale*len(Z)+sum(weights.values()); s=K;t=K+1;arcs=[];matched=set()
        for e,(x,y,j) in L:
            u,v=(x,y) if x.bit_count()%2==0 else (y,x)
            if e in M:
                matched.update((u,v));arcs.extend([(v,u,inf),(u,v,inf if hard else weights[e])])
            else: arcs.append((u,v,inf))
        for x in range(K):
            if x not in matched: arcs.append((s,x,inf) if x.bit_count()%2==0 else (x,t,inf))
        for e,(x,y,j) in Z:
            u,v=(x,y) if x.bit_count()%2==0 else (y,x); arcs.append((v,u,scale))
        return maxflow(K+2,arcs,s,t)
    for k,w in enumerate(weights):
        assert cut(w,1)==best[k];counts['flow_checks']+=1
    assert cut(av,2)==best_av;counts['flow_checks']+=1
    assert cut({e:0 for e in M},1,True)==best_hard;counts['flow_checks']+=1
    if min(best)<best_hard: counts['soft_strictly_better_than_hard']+=1
    if min(best)<B0: counts['neutral_empty_improvement']+=1
    if min(best)<best_hard and B0>0 and 'example' not in examples:
        examples['example']={'n':n,'H':hex(H),'axis':i,'original_mixed_empty':B0,'best_hard':best_hard,'best_soft':min(best)}

examples={}
def main():
    counts={}
    e,_,f=cube(3); graphs=[h for h in range(1<<len(e)) if all(h&v!=v for ij,v in f)]
    c=Counter();counts['Q3']=c
    for h in graphs:
        for i in range(3):test(3,h,i,c)
    # Build all Q4 maxima from Q3 maximum facets (each must have 9 edges).
    e4,l4,f4=cube(4); q3max=[h for h in graphs if h.bit_count()==9]; q4max=[]
    for A,B in product(q3max,repeat=2):
        H=0
        for side,G in enumerate([A,B]):
            for idx,(x,y,j) in enumerate(e):
                if G>>idx&1:H|=1<<l4[x+(side<<3),j]
        for W in range(1<<8):
            if W.bit_count()!=6:continue
            J=H|sum(1<<l4[x,3] for x in range(8) if W>>x&1)
            if all(J&v!=v for ij,v in f4):q4max.append(J)
    assert len(q4max)==8
    c=Counter();counts['Q4_max']=c
    for h in q4max:
        for i in range(4):test(4,h,i,c)
    c=Counter();counts['Q4_soft_witnesses']=c
    for h in [0xc7bbc42a,0xe5bbc42a]:
        assert all(h&v!=v for ij,v in f4)
        test(4,h,3,c)
    # Exact finite Q5 examples from W58 checkpoint, same directional-first encoding.
    q5=[0xd6bc6e7a9b97f59b5bf9,0xd6bc697e9b97f59b5bf9,0xb6df79ef7a97e95cbff4]
    e5,l5,f5=cube(5);c=Counter();counts['Q5_witnesses']=c
    for h in q5:
        assert all(h&v!=v for ij,v in f5),hex(h)
        for i in range(5):test(5,h,i,c,False)
    print(json.dumps({'counts':counts,'examples':examples,'Q3_graphs':len(graphs),'Q4_maxima':len(q4max),'Q5_witnesses':[hex(h) for h in q5]},indent=2,sort_keys=True))
if __name__=='__main__':main()

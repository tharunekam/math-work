#!/usr/bin/env python3
"""Exhaust convex-position thrackles; modular lower bounds for exact slot ranks.
This is a finite incidence test, not a realization by equal-length diameter edges.
The nonparallel rational direction model is points (2^i, 4^i).
"""
from itertools import combinations
import json
import sys

P = 1000000007

def thrackles(n):
    edges = list(combinations(range(n), 2))
    adj = [sum(1 << j for j, (c,d) in enumerate(edges)
               if j>i and (len({a,b,c,d})<4 or a<c<b<d or c<a<d<b))
           for i,(a,b) in enumerate(edges)]
    def walk(mask, picked):
        yield picked
        while mask:
            bit=mask&-mask; mask-=bit; i=bit.bit_length()-1
            yield from walk(mask&adj[i], picked+(edges[i],))
    return walk((1<<len(edges))-1, ())

def structure(n, e):
    adj=[set() for _ in range(n)]
    for i,j in e: adj[i].add(j); adj[j].add(i)
    seen=set(); components=[]; cyc=()
    for v in range(n):
        if v in seen or not adj[v]: continue
        todo=[v]; seen.add(v); comp=[]
        while todo:
            x=todo.pop(); comp.append(x)
            for y in adj[x]-seen: seen.add(y); todo.append(y)
        components.append(comp)
        m=sum(len(adj[x]) for x in comp)//2
        assert m in (len(comp)-1,len(comp))
        internal={x for x in comp if len(adj[x])>=2}
        if m==len(comp):
            assert not cyc
            assert len(internal)%2==1 and len(internal)>=3
            assert all(len(adj[x]&internal)==2 for x in internal)
            cyc=tuple(j for j,(a,b) in enumerate(e) if a in internal and b in internal)
            assert len(cyc)==len(internal)
        else:
            assert all(len(adj[x]&internal)<=2 for x in internal)
    if cyc: assert len(components)==1
    return cyc, components, adj

def formula_cover(comp, adj):
    if len(comp)==2: return 1
    spine={x for x in comp if len(adj[x])>=2}
    forced={x for x in spine if adj[x]-spine}
    if not forced and all(len(adj[x]&spine)==2 for x in spine):
        return (len(spine)+1)//2
    todo=spine-forced; result=len(forced)
    while todo:
        x=todo.pop(); stack=[x]; size=0
        while stack:
            y=stack.pop(); size+=1
            neigh=adj[y]&todo; todo-=neigh; stack.extend(neigh)
        result+=size//2
    return result

def cover_brute(n,e):
    masks=[(1<<a)|(1<<b) for a,b in e]
    return min(s.bit_count() for s in range(1<<n) if all(s&m for m in masks))

def row(n,a,b,transverse=False):
    slope=(1<<a)+(1<<b)
    x,y=(-slope,1) if transverse else (1,slope)
    r=[0]*(2*n); r[2*a]=-x; r[2*a+1]=-y; r[2*b]=x; r[2*b+1]=y
    return r

def rank(rows):
    basis={}
    for r in rows:
        v=[x%P for x in r]
        for j in sorted(basis):
            if v[j]:
                c=v[j]; u=basis[j]
                v=[(a-c*b)%P for a,b in zip(v,u)]
        piv=next((j for j,x in enumerate(v) if x),None)
        if piv is not None:
            inv=pow(v[piv],-1,P); basis[piv]=[(a*inv)%P for a in v]
    return len(basis)

def main():
    out=[]
    for n in range(3,11):
        count=cyclic=cover_cases=rank_cases=0
        for e in thrackles(n):
            count+=1
            cyc,components,adj=structure(n,e)
            if cyc: cyclic+=1
            if n<=8:
                assert sum(formula_cover(comp,adj) for comp in components)==cover_brute(n,e)
                cover_cases+=1
            if n<=7:
                long=[row(n,*edge) for edge in e]
                trans=[row(n,*edge,True) for edge in e]
                for bad in range(1<<len(e)):
                    g=sum(not (bad>>j&1) for j in cyc)
                    delta=max(0,2-g) if cyc else 0
                    expected=len(e)+bad.bit_count()-delta
                    got=rank(long+[trans[j] for j in range(len(e)) if bad>>j&1])
                    assert got==expected,(n,e,bad,expected,got)
                    rank_cases+=1
        out.append(dict(n=n,relations=count,cyclic=cyclic,cover_cases=cover_cases,rank_cases=rank_cases))
        print(json.dumps(out[-1]),file=sys.stderr,flush=True)
    print(json.dumps(dict(prime=P,point_model='(2^i,4^i)',rows=out,totals={k:sum(x[k] for x in out) for k in ('relations','cyclic','cover_cases','rank_cases')}),indent=2))

if __name__=='__main__': main()

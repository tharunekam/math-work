#!/usr/bin/env python3
"""Exact rational reflection-path checks; actual graph checks use polynomial gcds.
No numerical eigensolver. Synthetic spectra are not asserted to be graphs.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
import json, random
import networkx as nx
import sympy as sp


def F(l):
    return Q(2,3)*l*(l*l-1)


def energy(values):
    return 4*sum(v*v for v in values)


def paths_for(vals):
    # One maximum matching for each exact reflection, with separate root copies.
    loc=defaultdict(list)
    for i,x in enumerate(vals):
        loc[x].append(i)
    adj=defaultdict(list)
    S=[]
    for c in (0,1):
        count=0
        for x in sorted(loc):
            y=-c-x
            if x<y and y in loc:
                for i,j in zip(loc[x],loc[y]):
                    adj[i].append((j,c)); adj[j].append((i,c)); count+=1
        S.append(len(vals)-2*count)
    seen=set(); comps=[]
    for i in range(len(vals)):
        if i in seen: continue
        stack=[i]; seen.add(i); comp=[]; edges=Counter()
        while stack:
            v=stack.pop(); comp.append(v)
            for w,c in adj[v]:
                edges[c]+=1
                if w not in seen: seen.add(w); stack.append(w)
        assert sum(edges.values())==2*(len(comp)-1)
        comps.append((comp,[len(comp)-edges[c] for c in (0,1)]))
    assert [sum(s[c] for _,s in comps) for c in (0,1)]==S
    return comps,S


def synthetic():
    checks=Counter(); rng=random.Random(5529061569)
    for l in range(0,61):
        for a in [Q(k,7) for k in range(-28,29)]+[-Q(l-1,2),-Q(l,2),-Q(l*l,2*l+1)]:
            e0=energy([a+i for i in range(l) for _ in range(2)])
            assert e0==8*l*(a+Q(l-1,2))**2+F(l)
            if l:
                e1=energy([a]+[a+i for i in range(1,l) for _ in range(2)]+[a+l])
                assert e1==8*l*(a+Q(l,2))**2+F(l)+2*l
                assert e1>=12*l-16
                checks['alternate_even']+=1
            eo=energy([a+i for i in range(l) for _ in range(2)]+[a+l])
            assert (2*l+1)*(eo-(F(l)+F(l+1))/2)==4*((2*l+1)*a+l*l)**2+l*(l+1)
            assert eo>=6*(2*l+1)-Q(94,5)
            checks['variance']+=2
        for m in range(1,41):
            B=Q(2,3)*m*(m+1)*(2*m+1); A=m*(m+1)
            assert F(l)-2*l*A+B==Q(2,3)*(l-m)*(l-m-1)*(l+2*m+1)>=0
            checks['support']+=1
    h=100
    for case in range(1200):
        vals=[]
        for _ in range(rng.randint(1,12)):
            a=Q(rng.randint(-42,42),7); k=rng.randint(1,15); c=rng.randrange(2)
            x=h+a if rng.randrange(2) else -(h+a)
            vals.append(x)
            for _ in range(k-1):
                x=-c-x; vals.append(x); c=1-c
        assert min(map(abs,vals))>1
        comps,S=paths_for(vals)
        E=energy([abs(x)-h for x in vals]); n=len(vals)
        for comp,s in comps:
            ec=energy([abs(vals[i])-h for i in comp]); k=len(comp)
            assert ec>=Q(k*(k*k-4),12)
            assert ec>=6*k-Q(44,5)*s[0]-10*s[1]
            checks['path_components']+=1
            checks['weighted_strict']+=ec>6*k-Q(44,5)*s[0]-10*s[1]
        assert E>=6*n-Q(44,5)*S[0]-10*S[1]
        for m in (1,2,3,4,5):
            A=m*(m+1); B=Q(2,3)*m*(m+1)*(2*m+1)
            assert E>=A*n-B*Q(sum(S),2)
        checks['synthetic_multisets']+=1
    # Exact sharp unsigned 4/6 path mixture, on distinct magnitude residues.
    vals=[]
    for l,rep in [(2,7),(3,2)]:
        for i in range(l):
            x=h-Q(l-1,2)+i; vals.extend([x,-x]*rep)
    comps,S=paths_for(vals); E=energy([abs(x)-h for x in vals])
    assert (len(vals),S,E)==(40,[0,18],60)
    checks['sharp_unsigned']={'order':len(vals),'S':S,'raw_deviation_energy':str(E)}
    # A five-root minimum odd path, sharp weighted odd intercept.
    vals=[h+Q(4,5),-h-Q(4,5),h-Q(1,5),-h+Q(1,5),h-Q(6,5)]
    comps,S=paths_for(vals); E=energy([abs(x)-h for x in vals])
    assert S==[1,1] and E==Q(56,5) and E==6*len(vals)-Q(44,5)*S[0]-10*S[1]
    checks['sharp_weighted_odd']={'order':len(vals),'S':S,'raw_deviation_energy':str(E)}
    return dict(checks)


def actual_graphs():
    # All connected C4-free atlas graphs of orders 2..7; select entire spectrum.
    # Remove |lambda| <= 1 exactly using squarefree factor Sturm counts.
    # No principal deletion in these finite controls, so this is the multiset
    # theorem tested on actual adjacency spectra, not a large-order witness.
    x=sp.Symbol('x'); result=Counter(); examples=[]
    def count_gt(p,a):
        return sum(mult*(int(f.count_roots(a,sp.oo))-int(f.eval(a)==0))
                   for f,mult in p.sqf_list()[1])
    def count_lt(p,a):
        return sum(mult*(int(f.count_roots(-sp.oo,a))-int(f.eval(a)==0))
                   for f,mult in p.sqf_list()[1])
    controls=[G for G in nx.graph_atlas_g() if len(G)>=2 and nx.is_connected(G)
              and all(len(set(G[u])&set(G[v]))<=1 for u in G for v in G if u<v)]
    # Stars are actual C4-free graphs with exact consecutive-magnitude paths.
    # These deliberately low-minimum-degree controls are not Ramsey witnesses.
    controls += [nx.disjoint_union_all([nx.star_graph(k*k) for k in ks])
                 for ks in [(2,3),(2,3,4),(3,4),(2,3,3,4)]]
    for G in controls:
        assert all(len(set(G[u])&set(G[v]))<=1 for u in G for v in G if u<v)
        result['graphs']+=1; ds=list(dict(G.degree()).values()); n=len(G)
        result['irregular']+=len(set(ds))>1
        M=sp.Matrix(nx.to_numpy_array(G,dtype=int).tolist()); p=sp.Poly(M.charpoly(x).as_expr(),x)
        g0=sp.gcd(p,sp.Poly(p.as_expr().subs(x,-x),x))
        g1=sp.gcd(p,sp.Poly(p.as_expr().subs(x,-1-x),x))
        n0=count_gt(p,1)+count_lt(p,-1)
        S0=n0-count_gt(g0,1)-count_lt(g0,-1)
        S1=n0-count_gt(g1,1)-count_lt(g1,-2)
        assert min(S0,S1)>=0 and (n0-S0)%2==0 and (n0-S1)%2==0
        T2=sum(ds); T4=2*sum(v*v for v in ds)-T2
        assert int(sp.trace(M**4))==T4
        for h in (1,2,3):
            raw=Q(n*h**4-2*h*h*T2+T4,h*h)
            rhs=Q((h+1)**2,4*h*h)*(6*n0-Q(44,5)*S0-10*S1)
            assert raw>=rhs
            result['graph_exact_bounds']+=1; result['positive_rhs']+=rhs>0
            if rhs>0 and len(examples)<4: examples.append([n,T2//2,h,n0,S0,S1,str(raw),str(rhs)])
    result=dict(result); result['positive_controls']=examples
    return result

if __name__=='__main__':
    print(json.dumps({'synthetic':synthetic(),'actual':actual_graphs(),'passed':True},sort_keys=True,indent=2))

"""Exact integer regression for cross-translate blocks, clique transport and labelled fibres."""
from collections import defaultdict, Counter
from itertools import combinations, combinations_with_replacement, product
from random import Random
from math import comb
rng=Random(48041)
counts=Counter()

def b3(a):
    vals=[sum(t) for t in combinations_with_replacement(a,3)]
    return len(vals)==len(set(vals))

def greedy(n):
    a=[0]
    while len(a)<n:
        x=a[-1]+1+rng.randrange(5)
        while not b3(a+[x]): x+=1
        a.append(x)
    return a

def difference_map(a):
    d={x-y:(x,y) for x in a for y in a if x!=y}
    assert len(d)==len(a)*(len(a)-1)
    return d

def check_transport(a, shifts, parts):
    k=len(shifts); A=set(a); D=difference_map(a)
    T=[{x+b for b in B} for x,B in zip(shifts,parts)]
    for i,j in product(range(k),repeat=2):
        if i!=j: assert not (T[i]&{shifts[j]+a0 for a0 in A})
    P=[]; M=[]
    for T_i in T:
        p=defaultdict(set); m=defaultdict(set)
        for v in T_i:
            for a0 in A:
                p[v-a0].add(v); m[v+a0].add(v)
        assert max(map(len,m.values()),default=0)<=2
        P.append(p); M.append(m)
    edge_counts=[]
    for i,j in combinations(range(k),2):
        E={(p,q) for p,q in product(T[i],T[j]) if q-p in D}
        blocks=set(); used_i=set(); used_j=set(); exclusive=0
        for w in M[i].keys()&M[j].keys():
            left,right=M[i][w],M[j][w]
            assert not (used_i&left or used_j&right)
            used_i|=left; used_j|=right
            block=set(product(left,right)); assert not blocks&block
            blocks|=block; counts['blocks']+=1
            if all(w not in M[l] for l in range(k) if l not in (i,j)): exclusive+=len(block)
        assert E==blocks
        edge_counts.append((len(E),exclusive))
        counts['edge_cells']+=len(T[i])*len(T[j]); counts['cross_edges']+=len(E)
    expected_p=set(); expected_m=set()
    for u in set.intersection(*(set(p) for p in P)):
        expected_p.update(product(*(p[u] for p in P)))
    for w in set.intersection(*(set(m) for m in M)):
        expected_m.update(product(*(m[w] for m in M)))
    assert not expected_p&expected_m
    actual=set()
    for t in product(*T):
        counts['transversal_candidates']+=1
        if all(q-p in D for p,q in combinations(t,2)): actual.add(t)
    assert actual==expected_p|expected_m
    for E,R in edge_counts:
        assert len(expected_p)<=R<=E
        if k==3: assert len(actual)<=2*E
    assert comb(k,2)*len(expected_p)<=sum(R for E,R in edge_counts)
    counts['ordinary_transversals']+=len(expected_p); counts['reflected_transversals']+=len(expected_m)
    counts['transport_tests']+=1
    return len(expected_p),len(expected_m),edge_counts

def cycle_checks(S,W):
    U=defaultdict(dict); V=defaultdict(dict)
    for s,w in product(S,W):
        u,v=s-w,s+w
        assert v not in U[u] and u not in V[v]
        U[u][v]=w; V[v][u]=w
    # Index pair of left vertices by the unique right neighbour, checking all potential C4s.
    common={}; adj=defaultdict(set)
    for v,N in V.items():
        for u1,u2 in combinations(sorted(N),2):
            assert (u1,u2) not in common
            common[u1,u2]=v; adj[u1].add(u2); adj[u2].add(u1)
            counts['common_neighbor_pairs']+=1
    for u1,neighbors in adj.items():
        for u2,u3 in combinations(sorted(u for u in neighbors if u>u1),2):
            if u3 not in adj[u2]:continue
            v1,v2,v3=common[u1,u2],common[u2,u3],common[u1,u3]
            if len({v1,v2,v3})!=3:continue
            a,b,c,d,e,f=[U[u][v] for u,v in ((u1,v1),(u2,v1),(u2,v2),(u3,v2),(u3,v3),(u1,v3))]
            assert (a,b,c)==(d,e,f) and len({a,b,c})==3
            ss=[u+U[u][v] for u,v in ((u1,v1),(u2,v1),(u2,v2),(u3,v2),(u3,v3),(u1,v3))]
            t=u1
            assert ss==[t+a,t+2*a-b,t+2*a-2*b+c,t+2*c-2*b+a,t+2*c-b,t+c]
            assert len(set(ss))==6 and set(ss)<=set(S)
            counts['hexagons']+=1
    return U,V

def check_fibres(a, X,Y,Z,W):
    assert len(set(X+Y+Z+W))==len(X)+len(Y)+len(Z)+len(W)
    S={x+y-z:(x,y,z) for x,y,z in product(X,Y,Z)}
    assert len(S)==len(X)*len(Y)*len(Z)
    Wdiff=difference_map(W)
    U,V=cycle_checks(S,W)
    counts['fibre_graphs']+=1; counts['incidence_edges']+=len(S)*len(W)
    for sign, graph in ((1,U),(-1,V)):
        for centre,neighbors in graph.items():
            recs=[S[centre+sign*w]+(w,) for w in neighbors.values()]
            for i in range(4): assert len({r[i] for r in recs})==len(recs)
            counts['matching_fibres']+=1
    for s1,s2 in combinations(S,2):
        d=s1-s2
        common=sum(a==b for a,b in zip(S[s1],S[s2]))
        if d in Wdiff:assert common==0;counts['adjacent_disjoint_checks']+=1
        if d%2==0 and d//2 in Wdiff: assert common<=1; counts['double_gap_checks']+=1
    E=len(S)*len(W); H=max(a)-min(a)
    # all test rows nonnegative with minimum zero
    L=4*H+1
    large=0
    for u,nb in U.items():
        for v,w in nb.items():
            s=u+w
            assert {u+w1 for w1 in W}&{v-w2 for w2 in W}=={s}
            if 4*L*len(nb)>=E and 4*L*len(V[v])>=E: large+=1
            for w1,w2 in product(nb.values(),V[v].values()):
                if w1==w or w2==w: continue
                assert sum(x==y for x,y in zip(S[u+w1],S[v-w2]))<=1
                counts['cross_role_checks']+=1
    assert 2*large>=E
    counts['joint_large_edges']+=large

rows=[[0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074]]
rows += [greedy(rng.randint(7,12)) for _ in range(22)]
for a in rows:
    assert b3(a); counts['rows']+=1
    D=difference_map(a)
    # Sharp example with shifts in A, full parent intersection removed.
    k=rng.randint(3,min(5,len(a)-1)); shifts=rng.sample(a,k); B=sorted(set(a)-set(shifts))
    P,Q,ec=check_transport(a,shifts,[B]*k)
    assert P==len(B) and Q==0 and all(x==y==P for x,y in ec)
    counts['sharp_examples']+=1
    # Random shifts, trimmed against full parent translates, including native gaps.
    for _ in range(24):
        k=rng.randint(3,4)
        choices=list(set([0]+list(D)+[rng.randrange(-max(a),max(a)+1) for _ in range(12)]))
        shifts=rng.sample(choices,k)
        parts=[]
        for i,x in enumerate(shifts):
            B=[b for b in a if all(x+b-y not in a for y in shifts if y!=x)]
            parts.append([b for b in B if rng.random()<.8])
        check_transport(a,shifts,parts)
    for _ in range(12):
        q=a[:];rng.shuffle(q); cuts=sorted(rng.sample(range(1,len(q)),3)); i,j,k=cuts
        check_fibres(a,q[:i],q[i:j],q[j:k],q[k:])
# Independent nonvacuous hexagon checks, using dense S and a true B3 label set.
for W in ([0,1,4],[0,1,4,16],[0,4,5,23,44]):
    assert b3(W)
    cycle_checks(range(-100,101),W)
assert counts['hexagons']>0
# Exact planted pair of opposite fibres sharing one noncentral X role.
# Take independent base-20 digits for x0,y0,z0,w0,x1,y1,z1,y2,z2.
# Derive w1,w2 so that both opposite fibres contain the central record.
x0,y0,z0,w0,x1,y1,z1,y2,z2=[20**i for i in range(9)]
s0=x0+y0-z0
w1=x1+y1-z1-s0+w0
w2=s0-(x1+y2-z2)+w0
roles=[[x0,x1],[y0,y1,y2],[z0,z1,z2],[w0,w1,w2]]
shift=-min(sum(roles,[]))
roles=[[v+shift for v in R] for R in roles]
a=sorted(sum(roles,[])); assert len(set(a))==len(a) and b3(a)
before=counts['cross_role_checks']
check_fibres(a,*roles)
assert counts['cross_role_checks']>before
counts['planted_joint_fibre_checks']=counts['cross_role_checks']-before
# Exact planted 6-cycle inside a genuine signed-triple record set.
a0,b0,c0,t=[20**i for i in range(4)]
ss=[t+a0,t+2*a0-b0,t+2*a0-2*b0+c0,t+2*c0-2*b0+a0,t+2*c0-b0,t+c0]
X=[20**i for i in range(4,10)];Y=[20**i for i in range(10,16)]
Z=[x+y-s for x,y,s in zip(X,Y,ss)];W=[a0,b0,c0]
roles=[X,Y,Z,W]; shift=-min(sum(roles,[]))
roles=[[v+shift for v in R] for R in roles]
a=sorted(sum(roles,[])); assert len(set(a))==len(a) and b3(a)
before=counts['hexagons']
check_fibres(a,*roles)
assert counts['hexagons']>before
counts['planted_signed_hexagons']=counts['hexagons']-before
print(dict(counts))

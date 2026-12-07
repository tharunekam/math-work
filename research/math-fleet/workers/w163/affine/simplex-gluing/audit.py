import itertools as it, random, json
from math import comb
from collections import Counter

def rank(rows):
    basis={}
    for r in rows:
        while r:
            j=r.bit_length()-1
            if j in basis:r^=basis[j]
            else:basis[j]=r;break
    return len(basis)

def indep(A):
    return not A or rank(a^A[0] for a in A[1:])==len(A)-1

def dirs(A):return {a^b:(i,j) for (i,a),(j,b) in it.combinations(enumerate(A),2)}
def planes(A):
    return {tuple(sorted((a^b,b^c,a^c))) for a,b,c in it.combinations(A,3)}
def components(n, edges):
    p=list(range(n))
    def find(i):
        while p[i]!=i:i=p[i]
        return i
    for i,j in edges:p[find(i)]=find(j)
    return len({find(i) for i in range(n)})
def graph_delta(n,edges):
    idx={e:i for i,e in enumerate(sorted(edges))}
    triangles=[]
    for i,j,k in it.combinations(range(n),3):
        es=[(i,j),(i,k),(j,k)]
        if all(e in idx for e in es):triangles.append(sum(1<<idx[e] for e in es))
    return len(edges)-n+components(n,edges)-rank(triangles)
def induced_cycles(n,edges):
    # Small exhaustive audit: connected induced degree-two subgraphs.
    for k in range(4,n+1):
        for vs in it.combinations(range(n),k):
            ids={v:i for i,v in enumerate(vs)}
            es=[(ids[i],ids[j]) for i,j in edges if i in ids and j in ids]
            if len(es)==k and all(x==2 for x in Counter(it.chain.from_iterable(es)).values()) and components(k,es)==1:
                yield set(vs)

def full_delta(A):
    ps=planes(A);pi={p:i for i,p in enumerate(ps)}
    ds={d:i for i,d in enumerate({x^y for x,y in it.combinations(A,2)})}
    def pt(a,b,c):return tuple(sorted((a^b,b^c,a^c)))
    dr=rank(sum(1<<ds[d] for d in p) for p in ps)
    w=rank((1<<pi[pt(a,b,c)])^(1<<pi[pt(a,b,d)])^(1<<pi[pt(a,c,d)])^(1<<pi[pt(b,c,d)]) for a,b,c,d in it.combinations(A,4))
    return len(ps)-dr-w

counts=Counter()
def check(B,C,full=False,cycles=True):
    assert indep(B) and indep(C)
    db,dc=dirs(B),dirs(C); J=db.keys()&dc.keys()
    G={db[d] for d in J}; H={dc[d] for d in J}
    d=graph_delta(len(B),G)
    assert d==graph_delta(len(C),H)
    assert 0<=d<=max(0,(min(len(B),len(C))-2)//3)
    counts['pair_checks']+=1;counts['positive_defects']+=d>0
    if cycles:
        cyclic_sets=list(induced_cycles(len(B),G))
        assert len(cyclic_sets)==d
        for cyc in cyclic_sets:
            assert len(cyc)>=5
            counts['induced_cycles']+=1
            outside=set(range(len(B)))-cyc
            while outside:
                todo=[outside.pop()];D=set(todo)
                while todo:
                    v=todo.pop();nbr={b if a==v else a for a,b in G if v in (a,b)}&outside
                    outside-=nbr;D|=nbr;todo.extend(nbr)
                N={v for v in cyc if any(tuple(sorted((v,w))) in G for w in D)}
                assert len(N)<=2 and (len(N)<2 or tuple(sorted(N)) in G)
                counts['cycle_attachment_checks']+=1
    if full:
        t=1<<max(max(B,default=0),max(C,default=0)).bit_length()
        assert full_delta(B+[t^c for c in C])==d
        counts['full_tetrahedron_rank_checks']+=1
    return d

# Every normalized simplex C in F2^4, for every canonical simplex B.
for k in range(0,5):
    for cc in it.combinations(range(1,16),k):
        C=[0,*cc]
        if indep(C):
            for b in range(1,6):check([0]+[1<<i for i in range(b-1)],C)
# Independent random pairs, including independently translated sets.
rng=random.Random(163)
def rand_simplex(d,n):
    a=[0]
    while len(a)<n:
        x=rng.randrange(1,1<<d)
        if indep(a+[x]):a.append(x)
    t=rng.randrange(1<<d)
    return [x^t for x in a]
for i in range(2500):
    d=rng.randrange(2,10); B=rand_simplex(d,rng.randrange(1,d+2));C=rand_simplex(d,rng.randrange(1,d+2))
    check(B,C,full=i<200)
# Shared-edge pentagon bouquet and unequal-size variants.
for t in range(1,31):
    B=[0,1];C=[0,1]
    for j in range(t):
        a,b,c=(1<<(3*j+i) for i in (1,2,3))
        B += [1^a,1^a^b,1^a^b^c]; C += [1^b,a^c,c]
    assert check(B,C,full=t<=4,cycles=False)==t
    counts['sharp_bouquets']+=1
    for extra in (1,2):
        D=[1<<(3*t+1+j) for j in range(extra)]
        assert check(B+D,C+D,cycles=False)==t
        assert check(B+D,C+D+[1<<(3*t+4)],cycles=False)==t
        counts['sharp_size_variants']+=2
# Near-simplex stability estimate; both sides may have affine dependencies.
for i in range(300):
    d=rng.randrange(3,6);B0=rand_simplex(d,rng.randrange(2,d+2));C0=rand_simplex(d,rng.randrange(2,d+2))
    B=B0+rng.sample([x for x in range(1<<d) if x not in B0],rng.randrange(3))
    C=C0+rng.sample([x for x in range(1<<d) if x not in C0],rng.randrange(3))
    J=(set(dirs(B))&set(dirs(C)));J0=set(dirs(B0))&set(dirs(C0))
    pB,pC=planes(B),planes(C);dd={x:j for j,x in enumerate(set(dirs(B))|set(dirs(C)))}
    def rows(P):return [sum(1<<dd[x] for x in p) for p in P]
    g=rank(rows(pB))+rank(rows(pC))-rank(rows(pB|pC))-rank(rows(pB&pC))
    assert g<=check(B0,C0,cycles=False)+len(J-J0)
    counts['near_simplex_glue_checks']+=1
print(json.dumps(dict(sorted(counts.items())),sort_keys=True))

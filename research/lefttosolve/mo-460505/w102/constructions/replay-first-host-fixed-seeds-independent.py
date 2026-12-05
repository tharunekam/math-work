import itertools as it, functools, json, hashlib, collections
# Frozen sample row and factorization 393, transcribed from the pinned blobs
# 5ef40b2fcd50d12856f7ec68df99b7134bb1e2ce and f9b1dadfe373c8fd647d8b585bf8b5641dfd642f.
row = {'factorization':393,'infinity':2,'rows':[[0,1,0,0,0,0],[1,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,0,0],[0,1,1,1,1,1],[2,1,1,2,2,2],[0,0,0,0,0,1],[0,0,1,0,0,0],[0,0,0,0,1,0]],'phases':[0,2,2,0,0,0,1,1,1]}
matching='0123456789 0214365879 0315274968 0413285769 0512394678 0618243759 0719263548 0817293456 0916253847'
expected_hash='eed64137710d7f2c9c59de6d0c5daca6fe7ff98bbcb856ad5f3ea74cbb6a285e'
V=list(it.product(range(3),repeat=7)); ix={v:i for i,v in enumerate(V)}
neg=[ix[tuple(-a%3 for a in v)] for v in V]
@functools.lru_cache(None)
def add(a,b): return ix[tuple((x+y)%3 for x,y in zip(V[a],V[b]))]
def sub(a,b):return add(a,neg[b])
def pr(a):return min(a,neg[a])
def line(a,b):return {a,b,pr(add(a,b)),pr(sub(a,b))}
pg=[i for i in range(1,2187) if i==pr(i)]; pind={p:i for i,p in enumerate(pg)}
pairs=lambda s:it.combinations(s,2)
D={1:0,2:0};gs=[];holes=[];used=set();labels=[x for x in range(10) if x!=2]
for m in matching.split():
    edges=[tuple(map(int,m[i:i+2])) for i in range(0,10,2)]
    c=next(next(i for i in e if i!=2) for e in edges if 2 in e)
    for a,b in edges:
        if 2 in (a,b):continue
        abc=[labels.index(x) for x in (a,b,c)]
        xs=[ix[tuple(row['rows'][i]+[(row['phases'][i]+j)%3])] for i,j in zip(abc,(0,0,1))]
        t=add(xs[0],add(xs[1],xs[2]));g={pr(sub(x,y)) for x,y in pairs(xs)}
        for d in g:D[d]=D[neg[d]]=t
        h=pr(t);g.add(h);assert len(g)==4 and not (g&used);used|=g;gs.append(g);holes.append(h)
Q=[ix[tuple(r+[z])] for r in row['rows'] for z in range(3)];realized={pr(sub(a,b)) for a,b in pairs(Q)}
g,h=gs[0],holes[0];hosts=set()
for a in pg:
    if a in g:continue
    H=frozenset.union(frozenset(g),*(line(p,a) for p in g))
    assert len(H)==13
    if H&used==g and H&realized==g&realized:hosts.add(H)
choices=[]
for H in hosts:
    for a,v in it.product(H-g,g-{h}):
        A,B=line(h,a),line(a,v);triangle=g|A|B;S=H-triangle
        assert len(S)==4
        if 1 in triangle or S&used or any(1 in line(x,y)-{x,y} for x,y in pairs(S)):continue
        choices.append((v,a,A-{a},B-{v},S))
choices.sort(key=lambda x:x[:2]);order=[];reject=[];counts=collections.Counter();first=(0,120,729);second=(1823,1860,1741)
def nonlinear(T,tri):
    t=functools.reduce(add,tri,0)
    return len(set(tri))==3 and any(sub(a,b) in T and T[sub(a,b)]!=t for a,b in pairs(tri))
def close(T,S):
    S=set(S)
    while len(S)<28:
        new=S|{sub(T[sub(a,b)],add(a,b)) for a,b in pairs(sorted(S)) if sub(a,b) in T}
        if new==S:break
        S=new
    return S
def test(T):
    if not nonlinear(T,first) or not nonlinear(T,second):return None
    X,Y=close(T,first),close(T,second)
    if len(X)>=28:return 'first-seed-oversized'
    if len(Y)>=28:return 'second-seed-oversized'
    C=X&Y
    if len(C)<3 or len(close(T,X|Y))<28:return None
    if len(C)>=4 or nonlinear(T,sorted(C)):return 'oversized-common-plane'
    t=functools.reduce(add,C,0);ds={sub(a,b) for a,b in pairs(sorted(C))}
    if any(d in T and T[d]!=t for d in ds):return 'forced-line-conflict'
    for d in ds:T[d]=T[neg[d]]=t
    if t and T.get(t)==0:
        d=min(ds);W={add(a,b) for a,b in it.product((0,d,neg[d]),(0,t,neg[t]))}
        assert len(W)==9 and nonlinear(T,(0,d,t))
        assert all(sub(a,b) in T and sub(T[sub(a,b)],add(a,b)) in W for a,b in pairs(W))
        return 'forced-nonnative-line-with-native-hole'
for v,a,A,B,S in choices:
    for sa,sv in it.product(range(2),repeat=2):
        order.append([pind[v],pind[a],sa,sv]);T=D.copy()
        for dirs,t in ((A,neg[a] if sa else a),(B,neg[v] if sv else v),(S,0)):
            for d in dirs:
                assert T.get(d,t)==t;T[d]=T[neg[d]]=t
        reason=test(T)
        if reason:reject.append(len(order));counts[reason]+=1
sha=lambda x:hashlib.sha256(json.dumps(x,separators=(',',':')).encode()).hexdigest()
assert len(order)==4212 and sha(order)==expected_hash
assert {1,2,1405,1406,2809,2810}<=set(reject)
print(json.dumps({'placements':len(order),'order_sha256':sha(order),'excluded':len(reject),'previous_six_replayed':True,'new_exclusions':len(reject)-6,'unclassified':len(order)-len(reject),'counts':counts,'excluded_ids_sha256':sha(reject),'excluded_ids':reject},separators=(',',':')))

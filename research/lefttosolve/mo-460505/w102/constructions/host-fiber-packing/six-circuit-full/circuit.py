from itertools import combinations, permutations, product
from collections import Counter

def match(v):
    if not v: yield (); return
    a,*w=v
    for b in w:
        for m in match([x for x in w if x!=b]): yield tuple(sorted(((a,b),)+m))
M=list(match(list(range(6))))
assert len(M)==15
P=list(permutations(range(6)))
perms=[tuple(M.index(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in m))) for m in M) for p in P]
sets=set(combinations(range(15),7)); reps=[]
while sets:
    s=min(sets); orbit={tuple(sorted(p[i] for i in s)) for p in perms}; sets-=orbit
    c=Counter(e for i in s for e in M[i]);
    if max(c.values())<=2: reps.append((s,len(orbit)))
print('reps',len(reps),'sets',sum(n for _,n in reps),flush=True)
# use encoded ternary coordinate arithmetic in U, and normalized exterior representatives (r,1)
V=list(product(range(3),repeat=5)); index={x:i for i,x in enumerate(V)}
add=[[index[tuple((a+b)%3 for a,b in zip(x,y))] for y in V] for x in V]
neg=[index[tuple(-a%3 for a in x)] for x in V]
A=[index[tuple(int(i==j) for j in range(5))] for i in range(5)]+[index[(2,)*5]]
def sub(a,b): return add[a][neg[b]]
def shifts(e):
    a,b=map(A.__getitem__,e)
    return [add[x][y] for x in (a,neg[a]) for y in (b,neg[b])]
D={e:set(shifts(e)) for e in combinations(range(6),2)}
# each pair host has affine 9-point cell, four projective points at infinity
cells={e:[frozenset(add[r][add[x][y]] for x in (0,A[e[0]],neg[A[e[0]]]) for y in (0,A[e[1]],neg[A[e[1]]])) for r in range(243)] for e in D}
# cap among exterior points and with frame at infinity
AD=set(A)|{neg[a] for a in A}
def cap(R):
    return len(set(R))==len(R) and all(sub(a,b) not in AD for a,b in combinations(R,2)) and all(add[add[a][b]][c]!=0 for a,b,c in combinations(R,3))

def component_search(S):
    labels=sorted(set(e for i in S for e in M[i])); owners={e:[i for i in S if e in M[i]] for e in labels}
    tree=[S[0]]; par={}
    while len(tree)<len(S):
        for e,ij in owners.items():
            if len(ij)==2 and sum(i in tree for i in ij)==1:
                a,b=ij if ij[0] in tree else ij[::-1]; tree.append(b);par[b]=(a,e);break
        else: raise AssertionError('disconnected')
    R={tree[0]:0}; counts=Counter(); survivors=[]
    def dfs(k):
        if k<len(tree):
            b=tree[k];a,e=par[b]
            for d in D[e]:
                R[b]=add[R[a]][d];dfs(k+1)
            del R[b];return
        counts['assignments']+=1
        if any(len(ij)==2 and sub(R[ij[0]],R[ij[1]]) not in D[e] for e,ij in owners.items()): return
        counts['relations']+=1
        if not cap(list(R.values())):return
        counts['cap']+=1
        C={e:cells[e][R[ij[0]]] for e,ij in owners.items()}
        if any(set(R[i] for i in S if R[i] in C[e])!=set(R[i] for i in ij) for e,ij in owners.items()):return
        # physical intersections at infinity: disjoint A pairs have disjoint vector spans (any four independent)
        # shared A pair endpoint gives one point already, so affine cells cannot meet.
        if any((len(C[e]&C[f])>1 or (C[e]&C[f] and set(e)&set(f))) for e,f in combinations(labels,2)):return
        counts['cells']+=1
        # forced unknown positive whenever two cells intersect outside known L.
        required={e:set(R[i] for i in ij) for e,ij in owners.items()}
        for e,f in combinations(labels,2):
            required[e]|=C[e]&C[f];required[f]|=C[e]&C[f]
        # candidate fourth points lie in L + signed A pair; any forced intersection must be such a point
        opts={}
        for e,ij in owners.items():
            if len(required[e])>2:return
            x=R[ij[0]]
            if len(required[e])==2:
                y=next(iter(required[e]-{x}))
                if sub(y,x) not in D[e]:return
                opts[e]=[y]
            else:opts[e]=[add[x][d] for d in D[e]]
        counts['forced']+=1
        # any completion exterior positive cannot appear in cell except as one of its two shorts.
        # DFS on one unknown per host. For each candidate, check cap and all other cell incidences.
        choices={e:set(R[i] for i in ij) for e,ij in owners.items()}
        known=set(R.values()); order=sorted(labels,key=lambda e:len(opts[e]))
        def complete(k,points):
            if k==len(order):return True
            e=order[k];x=R[owners[e][0]]
            for y in opts[e]:
                if y in points and y not in required[e]:continue
                # y in another cell iff an intersection; then it must be forced there
                if any(y in C[f] and y not in required[f] for f in labels if f!=e):continue
                if not cap(list(points|{y})):continue
                if complete(k+1,points|{y}):return True
            return False
        if not complete(0,known):return
        counts['completion']+=1;survivors.append(tuple(R[i] for i in S))
    dfs(1); return counts,survivors

cache={}; tally=Counter()
for s,n in reps:
    owners=Counter(e for i in s for e in M[i]); groups=[]; left=set(s)
    while left:
        group={min(left)}
        while True:
            nxt=group|{i for i in left if any(set(M[i])&set(M[j]) for j in group)}
            if nxt==group:break
            group=nxt
        left-=group;groups.append(tuple(sorted(group)))
    results=[]
    for g in groups:
        if g not in cache:cache[g]=component_search(g)
        results.append(cache[g][0]);
    survives=all(r['completion'] for r in results)
    tally[('survives' if survives else 'excluded',tuple(sorted(map(len,groups))))]+=n
    print('rep',s,'orbit',n,'groups',groups,'counts',[dict(r) for r in results],flush=True)
print('TALLY',sorted(tally.items()),flush=True)

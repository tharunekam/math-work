"""Independent finite replay of the four-cycle obstruction at signed score 380."""
from itertools import combinations,product
from math import comb
from collections import Counter
import json
F={12:124}
for n in range(13,18):F[n]=n*F[n-1]//(n-3)
assert list(F.values())==[124,161,204,255,313,380]
n=17;y=F[17];d=y-F[16];pc=F[15]-y+2*d
assert (d,pc,n*F[16]-14*y)==(67,9,1)
rows=[16*F[15]-13*(F[16]-s) for s in (0,1)]
assert rows==[11,24] and 15*F[14]-12*F[15]==0
bases={m:y-m*d+comb(m,2)*pc for m in (3,4,5)}
tangent={m:k-F[17-m] for m,k in bases.items()}
assert tangent=={3:2,4:5,5:11}
# Compute all four-cycle labels directly from the deletion identities.
diag=[]
for a,b in product(range(1,12),repeat=2):
    x=[2-a,2-a,2-b,2-b]
    if min(x)<-1 or max(x)>1 or all(t==1 for t in x):continue
    if bases[4]-a-b-sum(x)>F[13]:continue
    diag.append([a,b])
assert diag==[[1,2],[2,1]]
assert 16-11-1==4
for p in range(3,12):
    possible=[v for v in range(12) if -1<=2-p-v<=1]
    if possible:assert p==3 and possible==[0] and all(p not in v for v in diag)
# Local incidence states on the two heavy endpoints and a common light triple.
sig=[x for x in (-1,0,1) if bases[5]-5-(6+x)<=F[12] and x!=1]
assert sig==[0]
def check_orientation(w):
    # Vertices 0,1 are heavy endpoints. The remaining w vertices are common
    # zero-pair neighbours. Arcs, blanks, and orientation choices cover all cases.
    A=[[0]*(w+2) for _ in range(w+2)]
    def fork(i,j,k):
        return ((A[i][j]==A[i][k]==1) or (A[j][i]==A[j][k]==1) or (A[k][i]==A[k][j]==1))
    V=tuple(range(2,w+2));L=tuple(combinations(V,2));T=tuple(combinations(V,3))
    cross=[(0,1)]+[(x,z) for x in (0,1) for z in V]
    count=Counter()
    for word in product((-1,0,1),repeat=len(cross)):
        for v,(i,j) in zip(word,cross):A[i][j]=v;A[j][i]=-v
        count['cross_total']+=1
        if any(not fork(0,1,z) for z in V):continue
        if any(sum(A[x][z]==1 for z in V)>1 for x in (0,1)):continue
        count['cross_admissible']+=1
        for intr in product((-1,0,1),repeat=len(L)):
            for v,(i,j) in zip(intr,L):A[i][j]=v;A[j][i]=-v
            if any(fork(x,i,j) for x in (0,1) for i,j in L):continue
            count['all_mixed_valid']+=1
            if all(fork(*t) for t in T):count['all_light_triples_forks']+=1
    return {k:count[k] for k in ('cross_total','cross_admissible','all_mixed_valid','all_light_triples_forks')}
K={w:check_orientation(w) for w in (3,4)}
assert K[3]['all_light_triples_forks']>0 and K[4]['all_light_triples_forks']==0
assert K[4]['all_mixed_valid']>0
assert all(comb(d,2)>=5*d-15 and comb(d,2)>=2*d-3 for d in range(17))
assert all((15-a+b+e==11)==(a==4+b+e) for a,b,e in product(range(16),range(16),range(12)))
Emin=(16*4+rows[1])//2
assert Emin==44
table=[]
# First proof from the two linear bounds, independent of Mantel.
for e in range(Emin,121):
    low2=2*(10*e-240)-3*(120-e)
    upper2=6*(e-44)
    assert low2==23*e-840 and low2>upper2
    table.append(low2-upper2)
# A distinct minimization of path/cycle counts over the possible integral
# degree and codegree sequences. Convex minimization by transfer to equal parts.
def balanced(slots,units):
    a,b=divmod(units,slots)
    return (slots-b)*comb(a,2)+b*comb(a+1,2)
ind=[]
for e in range(44,65):
    paths=balanced(16,2*e);cycles2=balanced(120-e,paths);cup=3*(e-44)
    assert cycles2>2*cup
    ind.append((paths,cycles2,cup))
print(json.dumps(dict(signed_caps=F,row_deficits=rows,deletion_bases=bases,deletion_tangents=tangent,cycle_diagonals=diag,
    orientations=K,fewest_A_edges=Emin,minimum_cycle_bound_difference_doubled=min(table),
    independent_min_paths=min(v[0] for v in ind),independent_min_cycles_twice=min(v[1] for v in ind),
    independent_max_cycles=max(v[2] for v in ind),signed_seventeen_upper=379),indent=2,sort_keys=True))

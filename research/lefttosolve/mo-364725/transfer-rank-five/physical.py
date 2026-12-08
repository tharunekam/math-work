"""An exact relative simplex pair with a physical transfer minor of order five and determinant five."""
from itertools import combinations
import json

T = tuple(range(5))
R = [tuple(x for x in T if x != i) for i in T]
C = [c for c in combinations(range(10), 5) if any(set(r) <= set(c) for r in R)]
H = [h for h in combinations(range(10), 6) if any(set(r) <= set(h) for r in R)]
pattern = [[0,0,0,1,1], [0,0,1,0,1], [0,1,1,1,0], [1,0,1,1,0], [1,1,0,0,1]]
U = [j for j,c in enumerate(C) if any(pattern[i][x-5] and c == tuple(sorted((*r,x)))
                                     for i,r in enumerate(R) for x in range(5,10))]
V = [j for j in range(len(C)) if j not in U]

def bd(r,c):
    if not set(r) < set(c) or len(c) != len(r)+1:
        return 0
    return (-1)**c.index(next(x for x in c if x not in r))

def mm(a,b):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]

def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def plus(a,b):
    return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]

def det(a):
    a=[list(r) for r in a]; n=len(a); prev=1; sign=1
    if not n: return 1
    for i in range(n-1):
        p=next((j for j in range(i,n) if a[j][i]),None)
        if p is None: return 0
        if p != i: a[p],a[i]=a[i],a[p]; sign=-sign
        pivot=a[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                z=a[j][k]*pivot-a[j][i]*a[i][k]
                assert z%prev==0
                a[j][k]=z//prev
        prev=pivot
    return sign*a[-1][-1]

def cone(src,dst):
    a=[[0]*len(src) for _ in dst]
    for j,s in enumerate(src):
        if 5 not in s:
            t=tuple(sorted((*s,5)))
            a[dst.index(t)][j]=(-1)**t.index(5)
    return a

A=[[bd(r,c) for c in C] for r in R]
D=[[bd(c,h) for h in H] for c in C]
assert mm(A,D)==[[0]*len(H) for _ in R]
P,Q=cone(R,C),cone(C,H)
assert mm(A,P)==eye(len(R))
assert plus(mm(D,Q),mm(P,A))==eye(len(C))
N=mm([[r[j] for j in U] for r in A],[D[j] for j in U])
assert N==[[-x for x in r] for r in mm([[r[j] for j in V] for r in A],[D[j] for j in V])]
assert all(abs(N[i][k]*N[j][l]-N[i][l]*N[j][k])<=1
           for i,j in combinations(range(len(R)),2) for k,l in combinations(range(len(H)),2))
major=[H.index((*T,x)) for x in range(5,10)]
minor=[[r[j] for j in major] for r in N]
assert minor==[[(-1)**i*x for x in r] for i,r in enumerate(pattern)]
assert det(minor)==5
units=[]
for i in range(len(R)):
    units.append(next(j for j,c in enumerate(zip(*N)) if abs(c[i])==1 and sum(abs(x) for x in c)==1))
assert abs(det([[r[j] for j in units] for r in N]))==1

def kernel(side):
    piv=[next(j for j in side if abs(A[i][j])==1 and sum(abs(r[j]) for r in A)==1)
         for i in range(len(R))]
    result=[]
    for j in side:
        if j in piv: continue
        x=[0]*len(C); x[j]=1
        for i,p in enumerate(piv): x[p]=-A[i][j]*A[i][p]
        assert all(sum(t*y for t,y in zip(r,x))==0 for r in A)
        result.append(x)
    return piv,result
p_u,k_u=kernel(U); p_v,k_v=kernel(V)
all_k=k_u+k_v+[list(c) for c in (list(zip(*D))[j] for j in units)]
nonpiv=[j for j in range(len(C)) if j not in p_u]
assert len(all_k)==len(nonpiv)
selected_det=det([[x[j] for x in all_k] for j in nonpiv])
assert abs(selected_det)==1
print(json.dumps({"ground":10,"row_faces":R,"middle_faces":C,"higher_faces":H,"U_indices":U,
 "exactness":{"AD_zero_entries":len(R)*len(H),"middle_contraction_entries":len(C)**2,
              "lower_contraction_entries":len(R)**2},
 "transfer":{"shape":[len(R),len(H)],"two_minors_checked":len(list(combinations(R,2)))*len(list(combinations(H,2))),
             "five_minor_higher_indices":major,"five_minor":minor,"five_minor_det":det(minor),
             "basis_higher_indices":units},
 "kernel_split":{"local_U_rank":len(k_u),"local_V_rank":len(k_v),"transfer_rank":len(units),
                 "full_kernel_rank":len(all_k),"basis_coordinate_det":selected_det}},indent=2))

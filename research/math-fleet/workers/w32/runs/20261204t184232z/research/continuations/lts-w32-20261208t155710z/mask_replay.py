"""Independent verification of stored physical points, actual mixed labels and bisector caps."""
from math import gcd,prod
from itertools import combinations,groupby
from collections import Counter
import json,sys
from bisector_exact import certificate

blocks=[[5,13,17],[101,109,113]]; ps=sum(blocks,[]);q=prod(ps)
def N(a):return a[0]*a[0]+a[1]*a[1]
def sq(a,b):return N(a)+N(b)-2*(a[0]*b[0]+a[1]*b[1])
def verify(c):
    A=[tuple(a) for a,w in c['A']];B=[tuple(b) for b,w in c['B']];n=len(A)
    assert len(A)==len(B) and len(set(A+B))==2*n
    assert all(0<N(a)<=q*c['T'] and N(a)%q==0 for a in A+B)
    all_labels=[]; inc=Counter(); maxfiber=0; minrow=n
    for a in A:
        row=sorted((sq(a,b),j) for j,b in enumerate(B)); all_labels.extend(d for d,j in row)
        fibers=[list(grp) for d,grp in groupby(row,key=lambda z:z[0])]
        minrow=min(minrow,len(fibers)); maxfiber=max(maxfiber,max(map(len,fibers)))
        for f in fibers:inc.update(combinations([j for d,j in f],2))
    for b in B:
        row=Counter(sq(a,b) for a in A);minrow=min(minrow,len(row));maxfiber=max(maxfiber,max(row.values()))
    assert all(d>0 and all(any(d%p==0 for p in block) for block in blocks) for d in all_labels)
    K=sum(1 for _ in groupby(sorted(all_labels))); G=gcd(*all_labels)
    assert K==c['final']['K'] and G==1 and minrow==c['final']['minrow'] and maxfiber==c['final']['maxfiber']
    ec=0;cc=0;zero=0; forced=0
    for j,k in combinations(range(n),2):
        ex,cap,F,counts,L=certificate(ps,q,c['T'],B[j],B[k])
        assert inc[j,k]<=ex<=cap
        ec+=min(ex,n);cc+=min(cap,n);zero+=ex==0;forced+=F>c['T']
    den=n*n+2*ec
    return dict(T=c['T'],n=n,K=K,gcd=G,complete_mixed_pairs=n*n,block_tests=2*n*n,minrow=minrow,maxfiber=maxfiber,actual_collision_incidence=sum(inc.values()),exact_full_disk_cap_sum=ec,CRT_cap_sum=cc,zero_capacity_B_pairs=zero,forced_excluded_B_pairs=forced,K_lower=(n**3+den-1)//den)
if __name__=='__main__':print(json.dumps([verify(c) for c in json.load(open(sys.argv[1]))],indent=2))

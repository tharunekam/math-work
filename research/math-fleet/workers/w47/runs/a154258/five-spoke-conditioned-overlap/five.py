from itertools import combinations
from fractions import Fraction as F
from math import prod
from functools import lru_cache
import json
from verify_independent import hits,ident
P=(7,11,13,17,19,23,29,31)
BASES=((2,0),(4,0),(0,2),(2,2),(4,2))
rows=json.load(open('support_receipts.json'))
def sub(V,k=0,l=None):
    for i in range(k,len(V)+1 if l is None else l+1):yield from combinations(V,i)
def rem(U,S):return tuple(x for x in U if x not in S)
def bit_cost(k,step):
    # Sum floor(log2) over the k smallest positive candidates step*j +/-1, j>=1.
    z=0; v=2
    while True:
        c=v//step+(v-2)//step
        if c>=k:return z
        z+=k-c;v*=2

def rank_bound(D,m,A):
    step=2*m*D;lo=0;hi=(A-1)//(10*((step-1).bit_length()-1))+1
    while hi-lo>1:
        k=(lo+hi)//2
        if 10*bit_cost(k,step)<A:lo=k
        else:hi=k
    assert 10*bit_cost(lo,step)<A<=10*bit_cost(lo+1,step)
    return lo

def rank5(U):
    D=prod(U);phiD=prod(q-1 for q in U)
    return rank_bound(D,1,7*phiD+30),rank_bound(D,3,14*phiD+30)
def weights(b):
    w={}
    for r in rows:
        S=tuple(r['support']);D=prod(S);val=F(0)
        for m,rank in zip((1,3),r['ranks']):
            _,found,u,_=rank;T=2*m*D
            val+=F(u,D)+sum(F(hits(p,D,*b),D*D) for p in found if ident(T,p) and all(not ident(T//q,p) for q in (2,*S,*((3,) if m==3 else ()))))
        if b!=(0,2):assert val==sum(F(x[0]) for x in r['costs'][str(b)])
        w[S]=val
    for U in combinations(P,5):w[U]=F(sum(rank5(U)),prod(U))
    return w

def polynomials(w,limit,n):
    z={():F(1)}
    for U in sub(P,1,n):
        z[U]=z[U[1:]]-sum(w[S]*z[rem(U,S)] for S in sub(U,1,min(limit,len(U))) if U[0] in S)
    return z

def sums(xs):
    a=[0]
    for x in xs:a += [y+x for y in a]
    return a

if __name__=='__main__':
    data={}; zall={}; zlow={}; w={}
    for b in BASES:
        w[b]=weights(b);zall[b]=polynomials(w[b],4,4);zlow[b]=polynomials(w[b],2,5)
        assert min(zall[b].values())>0
        print('base',b,'minimum <=4',str(min(zall[b].values())),flush=True)
    mins={b:None for b in BASES};counts={b:[0]*17 for b in BASES}; parity_counts=[[0]*17 for _ in range(2)]; totals=[0,0]; fail=[]
    for U in combinations(P,5):
        scale=prod(U)**2; H=list(sub(U,3)); C=rem(P,U)
        r={'U':U,'H':H,'rank5':rank5(U),'bases':{}}
        ok=[]
        for b in BASES:
            L=zlow[b][U]; A=[w[b][S]*zlow[b][rem(U,S)] for S in H]
            ints=[scale*x for x in [L,*A]];assert all(x.denominator==1 for x in ints)
            threshold,*costs=[x.numerator for x in ints]; ss=sums(costs); good=bytearray(x<threshold for x in ss);ok.append(good)
            for mask,g in enumerate(good):counts[b][mask.bit_count()]+=g
            marg=L-sum(sorted(A,reverse=True)[:2]);combined=marg*zall[b][C]
            if mins[b] is None or combined<mins[b][0]:mins[b]=(combined,U,marg)
            old=L-sum(A[:-1]);assert old<0 # all proper supports already fail
            # minimal cardinality obstruction for this full lower support family
            m=0; cum=F(0)
            for cost in sorted(A[:-1],reverse=True):
                m+=1;cum+=cost
                if cum>=L:break
            r['bases'][str(b)]={'low':threshold,'costs':costs,'complement':str(zall[b][C]),'good':sum(good),'proper_only':str(old),'min_bad_proper_high_count':m}
        for parity,ids in enumerate(((0,1,2),(3,4))):
            good=[any(ok[i][j] for i in ids) for j in range(1<<len(H))]
            totals[parity]+=sum(good)
            for mask,g in enumerate(good):parity_counts[parity][mask.bit_count()]+=g
            if not all(g for mask,g in enumerate(good) if mask.bit_count()<=2):raise AssertionError((U,parity))
            fail.append((U,parity,sum(good),min(mask.bit_count() for mask,g in enumerate(good) if not g)))
        data[str(U)]=r
    for b in BASES:print('base',b,'counts',counts[b],'two-high minimum with triple',mins[b])
    for parity in range(2):print('parity',parity,'patterns',totals[parity],'by count',parity_counts[parity],'of',56*(1<<16))
    print('all 56 five-vertex sets, both parities, all <=2 high-support patterns, with disjoint triple: PASS')
    print('all 280 full proper-support dependency polynomials negative; minimum obstructing high count by parity',[(i,min(x[3] for x in fail if x[1]==i)) for i in range(2)])
    assert mins[(0,2)][0]>0 and mins[(2,2)][0]>0
    json.dump({'components':data,'counts':{str(b):counts[b] for b in BASES},'parity_counts':parity_counts,'minima':{str(b):[str(x) for x in mins[b]] for b in BASES}},open('five_receipts.json','w'),indent=2)

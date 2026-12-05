"""Complete cyclic-anchor census on Hadamard quotient supports with unrestricted F5 labels."""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import argparse,json
import numpy as np
from quotients import derive

def masks_orbits():
    full=(1<<13)-1
    orbits={}
    for t in combinations(range(13),3):
        m=sum(1<<i for i in t)
        O=tuple(sorted({(m<<i|m>>(13-i))&full for i in range(13)}))
        orbits[O]=sum(1<<(13*i+j) for u in O for i,j in combinations((v for v in range(13) if u>>v&1),2))
    return [tuple(sorted(x+y)) for x,y in combinations(orbits,2) if len({(i,j) for u in x+y for i,j in combinations((v for v in range(13) if u>>v&1),2)})==78]

def assign(B,T):
    opts=[sum(1<<i for i,t in enumerate(T) if t&b==t) for b in B]
    assigned=[-1]*26
    def rec(rows,avail):
        if not rows:
            yield tuple(assigned);return
        r=min(rows,key=lambda j:(opts[j]&avail).bit_count())
        options=opts[r]&avail
        if not options:return
        nxt=tuple(i for i in rows if i!=r)
        while options:
            v=options&-options;options-=v
            assigned[r]=T[v.bit_length()-1]
            yield from rec(nxt,avail-v)
    yield from rec(tuple(range(26)),(1<<26)-1)

def solve(B,T):
    def members(m):return [i for i in range(13) if m>>i&1]
    rows=[members(m) for m in B]
    variables={(r,i):v for v,(r,i) in enumerate((r,i) for r,m in enumerate(B) for i in members(m^T[r]))}
    assert len(variables)==78
    differences=np.zeros((78,5,78),dtype=np.int16)
    for k,(i,j) in enumerate(combinations(range(13),2)):
        both=[r for r,b in enumerate(B) if b>>i&b>>j&1]
        assert len(both)==5
        for n,r in enumerate(both):
            for x,c in [(i,1),(j,-1)]:
                v=variables.get((r,x))
                if v is not None:differences[k,n,v]=c
    equations=list(differences.sum(axis=1))
    for (r,a),(s,b) in combinations(enumerate(B),2):
        common=members(a&b)
        if len(common)>=6:return 'repeated_row',0,0,None
        if len(common)!=5:continue
        eq=np.zeros(78,dtype=np.int16)
        for i in common:
            for k,sign in ((r,1),(s,-1)):
                v=variables.get((k,i))
                if v is not None:eq[v]=sign
        equations.append(eq)
    A=np.array(equations,dtype=np.int16)%5
    piv=[];rank=0
    for k in range(78):
        nz=np.flatnonzero(A[rank:,k])
        if not len(nz):continue
        j=rank+int(nz[0]);A[[rank,j]]=A[[j,rank]]
        A[rank]=A[rank]*[0,1,3,2,4][A[rank,k]]%5
        col=A[:,k].copy();col[rank]=0
        A=(A-col[:,None]*A[rank])%5
        piv.append(k);rank+=1
    free=[i for i in range(78) if i not in piv]
    if not free:return 'zero_kernel',rank,0,None
    Z=np.zeros((78,len(free)),dtype=np.int16)
    Z[free]=np.eye(len(free),dtype=np.int16);Z[piv]=-A[:rank,free]%5
    evaluated=(differences@Z)%5
    conditions=np.array([(evaluated[:,i]-evaluated[:,j])%5 for i,j in combinations(range(5),2)]).reshape((-1,len(free)))
    if np.any(~np.any(conditions,axis=1)):return 'repeated_difference',rank,0,None
    visited=0
    for p in range(len(free)):
        for tail in product(range(5),repeat=len(free)-p-1):
            v=[0]*p+[1]+list(tail);visited+=1
            if np.all((conditions@v)%5):
                x=(Z@v)%5; labels=[[int(x[variables[r,i]]) if (r,i) in variables else 0 for i in row] for r,row in enumerate(rows)]
                D=[[65]+[5*i+j for j in range(5)] for i in range(13)]
                D.extend([5*i+(d+t)%5 for i,d in zip(row,e)] for row,e in zip(rows,labels) for t in range(5))
                assert Counter(p for b in D for p in combinations(sorted(b),2))==Counter(combinations(range(66),2))
                return 'verified_design',rank,visited,D
    return 'hyperplanes_exhausted',rank,visited,None

def main():
    p=argparse.ArgumentParser();p.add_argument('--row-a',type=int,default=0);p.add_argument('--row-b',type=int,default=1);p.add_argument('--column',type=int,default=0);p.add_argument('--offset',type=int,default=0);args=p.parse_args()
    mats=[[int(s,16) for s in line.split()] for line in Path(__file__).with_name('had28.txt').read_text().splitlines()]
    Ts=masks_orbits(); census=Counter(); ranks=Counter(); support_with=0; totals=0; supported=0; vectors=0
    for k,M in enumerate(mats[args.offset:],args.offset):
        B=derive(M,args.row_a,args.row_b,args.column);any_k=False
        for T in Ts:
            any_t=False
            for triples in assign(B,T):
                status,rank,vec,D=solve(B,triples);census[status]+=1;ranks[rank]+=1;totals+=1;vectors+=vec
                any_t=any_k=True
                if D:
                    Path(f'verified-{k}-{totals}.json').write_text(json.dumps(D)+'\n')
            supported+=any_t
        support_with+=any_k
    print(json.dumps(dict(catalogue_matrices=len(mats)-args.offset,selected=[args.row_a,args.row_b,args.column],cyclic_steiner_systems=len(Ts),support_instances_with_matching=support_with,steiner_system_instances_with_matching=supported,anchor_assignments=totals,rank_histogram=dict(sorted(ranks.items())),outcomes=census,projective_vectors= vectors),sort_keys=True))
if __name__=='__main__':main()

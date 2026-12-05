"""Independent exact verifier for the endpoint deficiency bounds, using NumPy."""
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import json
import numpy as np


def trace_line(q,modulus):
    # Compute the linear trace map on a binary basis and evaluate it by
    # chunks. This is independent of looking up exponent i*q in a full table.
    def mul(a,b):
        z=0
        while b:
            if b&1:z^=a
            b>>=1;a<<=1
            if a&q**2:a^=modulus
        return z
    e=q.bit_length()-1
    basis=[]
    for j in range(2*e):
        a=1<<j;t=a
        for _ in range(e):t=mul(t,t)
        basis.append(a^t)
    tables=[]
    for off in range(0,2*e,8):
        t=[]
        for mask in range(256):
            value=0
            for k in range(min(8,2*e-off)):
                if mask>>k&1:value^=basis[off+k]
            t.append(value)
        tables.append(t)
    x=1;D=[];V=q*q-1
    for i in range(V):
        value=tables[0][x&255]
        if len(tables)>1:value^=tables[1][(x>>8)&255]
        if len(tables)>2:value^=tables[2][x>>16]
        if value==1:D.append(i)
        x<<=1
        if x&q**2:x^=modulus
        if i<V-1:assert x!=1
    assert x==1 and len(D)==q
    return np.array(D,dtype=np.int32)


def verify(main):
    q,V=main['q'],main['period']
    D=trace_line(q,main['polynomial']);E=np.sort(5*D%V)
    labels=np.concatenate((D,E))
    counts=np.zeros(V,dtype=np.uint8)
    for e in E:counts[(D-e)%V]+=1
    assert max(counts)==3
    rs=np.arange(1,1+V//2,dtype=np.int32)
    rs=rs[(rs%(q+1)!=0)&(counts[rs]==3)&(counts[V-rs]==3)]
    assert len(rs)==main['saturated_sign_pairs']
    which=np.full(V//2+1,-1,np.int32)
    which[rs]=np.arange(len(rs),dtype=np.int32)
    demands=np.zeros((4,len(rs)),dtype=np.uint8)
    scores=np.zeros((4,2*q),dtype=np.int32)
    small_coverage=[[] for _ in range(4)]
    pool={'D':D,'E':E}
    for i,row in enumerate(main['cases']):
        a,b=row['endpoints']
        possible=np.zeros(V,dtype=bool)
        for y in pool[b]:
            xs=pool[a][pool[a]<y]
            possible[y-xs]=1
        demands[i]=2-possible[rs].astype(np.int8)-possible[V-rs].astype(np.int8)
        assert np.bincount(demands[i],minlength=3).tolist()==row['missing_extreme_histogram']
        assert int(demands[i].sum())==row['total_pair_deficit']
    # For one typed label, count each incident sign class by recovering
    # neighbors from the complete modular multiset, clipping by its demand.
    for i,a in enumerate(labels):
        ds=np.abs(labels-a)
        idx=which[np.minimum(ds,V-ds)]
        hit,deg=np.unique(idx[idx>=0],return_counts=True)
        scores[:,i]=np.minimum(demands[:,hit],deg[None,:]).sum(axis=1)
        if q==32:
            for j in range(4):
                small_coverage[j].append(sum(1<<int(s) for s in hit if demands[j,s]))
    grouped=defaultdict(list)
    for i,a in enumerate(labels):grouped[int(a)].append(i)
    certified={}
    for i,row in enumerate(main['cases']):
        top=np.sort(scores[i])[::-1].cumsum()
        k=int(np.searchsorted(top,row['total_pair_deficit']))+1
        assert k==row['top_k_bound'] and top[k-1]==row['top_k_score']
        assert top[0]==row['max_label_score']
        assert (0 if k==1 else top[k-2])==row['top_previous_score']
        used=set();required=0
        for r in row['disjoint_residues']:
            deg=Counter()
            for x,ids in grouped.items():
                for a in ids:
                    for b in grouped.get((x+r)%V,()):
                        deg[a]+=1;deg[b]+=1
            assert sum(deg.values())==16 and not used.intersection(deg)
            used.update(deg)
            demand=int(demands[i,which[r]])
            required+=(demand+max(deg.values())-1)//max(deg.values())
        assert required==row['disjoint_clause_bound']
        assert max(required,k)==row['missing_labels_at_least']
        certified[row['endpoints']]=max(required,k)
        if q==32:
            assert demands[i].max()==1
            target=sum(1<<k for k,x in enumerate(demands[i]) if x)
            def covers(items):
                union=0
                for mask in items:union|=mask
                return union==target
            count=next(k for k in range(1,4) if any(covers(z) for z in combinations(small_coverage[i],k)))
            assert count==({'DD':3,'DE':2,'ED':2,'EE':3}[row['endpoints']])
            certified[row['endpoints']]=count
    order_bounds={}
    lookup={z['endpoints']:z for z in main['cases']}
    for order in ('DDEE','DEDE','DEED','EDDE','EDED','EEDD'):
        row=lookup[order[0]+order[-1]]
        gaps={order.rindex(c)-order.index(c) for c in 'DE'}
        order_bounds[order]=2*q-certified[row['endpoints']]+len(gaps)
    return dict(q=q,saturated_sign_pairs=len(rs),missing_labels=certified,
                retained_bound_with_repeated_labels=order_bounds)

if __name__=='__main__':
    source=Path(__file__).with_name('endpoints.json')
    print(json.dumps([verify(x) for x in json.loads(source.read_text())],indent=2))

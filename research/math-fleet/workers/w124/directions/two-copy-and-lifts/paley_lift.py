"""Construct and exactly test symmetry-restricted semicyclic 6-GDD lifts over F5."""
import argparse
import itertools
import json
from pathlib import Path
from collections import Counter
P=5

def rows_reduced(rows,n):
    """Normalized echelon basis, reduced in both directions."""
    basis={}
    for raw in rows:
        row=[x%P for x in raw]
        for i,b in sorted(basis.items()):
            if row[i]: row=[(x-row[i]*y)%P for x,y in zip(row,b)]
        if not any(row): continue
        lead=next(i for i,x in enumerate(row) if x)
        a=pow(row[lead],-1,P);row=[x*a%P for x in row]
        for i,b in list(basis.items()):
            if b[lead]: basis[i]=[(x-b[lead]*y)%P for x,y in zip(b,row)]
        basis[lead]=row
    return dict(sorted(basis.items()))

def quotient(blocks):
    incid=[(b,i) for b,B in enumerate(blocks) for i in B]
    positions={k:i for i,k in enumerate(incid)}
    by_pair={}
    for i,j in itertools.combinations(range(13),2):
        lines=[b for b,B in enumerate(blocks) if i in B and j in B]
        assert len(lines)==5
        by_pair[i,j]=lines
    return incid,positions,by_pair

def run(mult,character,nodes_cap,out):
    Q={x*x%13 for x in range(1,13)}
    blocks=sorted({tuple(sorted((t+x)%13 for x in L)) for t in range(13)
                   for L in [Q,set(range(1,13))-Q]})
    assert len(blocks)==26
    ix={B:b for b,B in enumerate(blocks)}
    incid,pos,by_pair=quotient(blocks);dim=len(incid);assert dim==156
    def vec(terms):
        v=[0]*dim
        for k,c in terms:v[pos[k]]+=c
        return [w%5 for w in v]
    equations=[]
    for b,B in enumerate(blocks):
        h=ix[tuple(sorted(mult*x%13 for x in B))]
        for x in B:equations.append(vec([((h,mult*x%13),1),((b,x),-character)]))
    for (i,j),bs in by_pair.items():
        equations.append(vec([c for b in bs for c in [((b,i),1),((b,j),-1)]]))
    basis=rows_reduced(equations,dim)
    free=[i for i in range(dim) if i not in basis]
    def reduced(terms):
        a=vec(terms)
        for i,b in basis.items():
            if a[i]:a=[(x-a[i]*y)%5 for x,y in zip(a,b)]
        return tuple(a[k] for k in free)
    conditions=set()
    failure=None
    for (i,j),bs in by_pair.items():
        for b,c in itertools.combinations(bs,2):
            w=reduced([((b,i),1),((b,j),-1),((c,i),-1),((c,j),1)])
            if not any(w):
                failure=dict(group_pair=[i,j],quotient_blocks=[b,c]);break
            k=next(x for x in w if x);w=tuple(x*pow(k,-1,5)%5 for x in w)
            conditions.add(w)
        if failure:break
    summary=dict(multiplier_mod_13=mult,label_multiplier_mod_5=character,
        quotient_blocks=26,linear_rank=len(basis),number_free=len(free),
        forced_equal_differences=failure)
    if failure:return {**summary,'status':'infeasible_by_linear_identity'}
    # Quotient out the common kernel of the nonvanishing forms, which is pure gauge.
    rowbasis=rows_reduced(sorted(conditions),len(free))
    piv=list(rowbasis)
    lc=[tuple(w[i] for i in piv) for w in sorted(conditions)]
    assert len(set(lc))==len(conditions)
    order=sorted(range(len(piv)),key=lambda j:-sum(w[j]!=0 for w in lc));m=len(order)
    lc=[tuple(w[i] for i in order) for w in lc]
    by_last=[[] for _ in range(m)]
    for w in lc:by_last[max(i for i,c in enumerate(w) if c)].append([(i,c) for i,c in enumerate(w) if c])
    summary.update(essential_dimension=m,hyperplanes=len(conditions))
    nodes=0;exhausted=False;successful=None;current=[0]*m
    def recurse(j,nonzero):
        nonlocal nodes,exhausted,successful
        if j==m:
            successful=list(current);return True
        for t in range(5 if nonzero else 2):
            nodes+=1
            if nodes>nodes_cap:exhausted=True;return True
            current[j]=t
            if any(sum(current[i]*v for i,v in row)%5==0 for row in by_last[j]):continue
            if recurse(j+1,nonzero or t!=0):return True
        return False
    recurse(0,False)
    summary.update(nodes=nodes,canonicalized_global_nonzero_scale=True)
    if successful is None:return {**summary,'status':'budget_incomplete' if exhausted else 'infeasible_after_exhaustion'}
    # Represent coordinates in the common-kernel quotient by setting nonpivots zero.
    v=[0]*dim
    for j,idx in enumerate(order):v[free[piv[idx]]]=successful[j]
    for i,b in basis.items():v[i]=-sum(b[k]*v[k] for k in free)%5
    labels=[[v[pos[b,x]] for x in B] for b,B in enumerate(blocks)]
    designs=[[65]+[5*x+s for s in range(5)] for x in range(13)]
    for B,label in zip(blocks,labels):
        for s in range(5):designs.append([5*x+(t+s)%5 for x,t in zip(B,label)])
    result=Counter(pair for B in designs for pair in itertools.combinations(sorted(B),2))
    assert result==Counter(itertools.combinations(range(66),2))
    candidate=out/f'paley-{mult}-{character}.json';candidate.write_text(json.dumps(designs)+'\n')
    return {**summary,'status':'constructed_verified','file':candidate.name,'labels':labels}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--nodes',type=int,default=1000000);p.add_argument('--out',type=Path,default=Path('.'));p.add_argument('--symmetries',type=str,default='4:1,4:4,3:1,12:1,12:4')
    args=p.parse_args()
    for item in args.symmetries.split(','):
        m,c=map(int,item.split(':'));print(json.dumps(run(m,c,args.nodes,args.out)),flush=True)

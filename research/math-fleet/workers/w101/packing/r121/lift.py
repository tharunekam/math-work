import numpy as np
import sympy as sp
from math import gcd, isqrt
from itertools import combinations
from collections import defaultdict, Counter

def families(side, geometry, limit):
    xs=sorted({0,side} | {u for _,x,y,w,h in geometry for u in (x,x+w)})
    ys=sorted({0,side} | {v for _,x,y,w,h in geometry for v in (y,y+h)})
    ribs=[(xs.index(x),xs.index(x+w),ys.index(y),ys.index(y+h)) for _,x,y,w,h in geometry]
    nx=len(xs)-2
    dim=nx+len(ys)-2
    m=len(geometry)
    A=np.zeros((m,dim),dtype=np.int64)
    b=np.zeros(m,dtype=np.int64)
    for i,(l,r,d,u) in enumerate(ribs):
        for j,v,n,start in [(l,-1,len(xs),0),(r,1,len(xs),0),(d,1,len(ys),nx),(u,-1,len(ys),nx)]:
            if j==n-1:b[i]+=v
            elif j>0:A[i,start+j-1]+=v
    piv=list(sp.Matrix(A.T).rref()[1])
    if len(piv)!=dim:return
    B=sp.Matrix(A[piv])
    den=int(abs(B.det()))
    acc=np.array(B.inv()*den,dtype=np.int64)
    slope=-acc@b[piv]
    fixed_side_coefficients=A@slope+b*den
    g,j=min((gcd(int(w),den),j) for j,w in enumerate(slope))
    period=den//g
    inv=pow(int(slope[j])//g,-1,period) if period>1 else 0
    maxside=isqrt(m*limit*(limit+1))
    orientation=np.arange(m,dtype=np.int64)
    for start in range(0,1<<m,2048):
        signs=1-2*((np.arange(start,min(1<<m,start+2048))[:,None]>>orientation)&1)
        intercept=signs[:,piv]@acc.T
        residual=signs*den-intercept@A.T
        if np.any(fixed_side_coefficients):
            equation=np.flatnonzero(fixed_side_coefficients)[0]
            divisor=fixed_side_coefficients[equation]
            sides=residual[:,equation]//divisor
            valid=(sides[:,None]*fixed_side_coefficients==residual).all(axis=1)
            cases=[(sides[valid],intercept[valid])]
        else:
            valid=(residual==0).all(axis=1)&(intercept[:,j]%g==0)
            intercept=intercept[valid]
            if not len(intercept):continue
            remainder=((-intercept[:,j]//g)*inv)%period
            cases=((remainder+shift,intercept) for shift in range(0,maxside+1,period))
        for sides,offsets in cases:
            keep=(sides>=2)&(sides<=maxside)&(sides%2==0)
            intercepts=offsets[keep]
            sizes=sides[keep]
            if not len(sizes):continue
            numerator=intercepts+sizes[:,None]*slope
            keep=(numerator%den==0).all(axis=1)
            values=numerator[keep]//den
            sizes=sizes[keep]
            if not len(sizes):continue
            zeros=np.zeros(len(sizes),dtype=np.int64)
            X=np.column_stack((zeros,values[:,:nx],sizes))
            Y=np.column_stack((zeros,values[:,nx:],sizes))
            keep=(np.diff(X)>0).all(axis=1)&(np.diff(Y)>0).all(axis=1)
            if not keep.any():continue
            X,Y,sizes=X[keep],Y[keep],sizes[keep]
            li,ri,di,ui=np.array(ribs).T
            widths=X[:,ri]-X[:,li];heights=Y[:,ui]-Y[:,di]
            labels=np.minimum(widths,heights)
            ordered=np.sort(labels,axis=1)
            keep=(ordered[:,-1]<=limit)&(np.diff(ordered)>0).all(axis=1)
            for idx in np.where(keep)[0]:
                size=int(sizes[idx]);invset=tuple(map(int,ordered[idx]))
                coords=[(int(labels[idx,i]),int(X[idx,l]),int(Y[idx,d]),int(widths[idx,i]),int(heights[idx,i])) for i,(l,r,d,u) in enumerate(ribs)]
                yield size,invset,coords

import argparse
import json
import subprocess
from functools import lru_cache
from pathlib import Path
from complements import verify, load_catalog, r121_rows

# Small-board inventory masks from pRizz's public MO-314229 H2 desk note 1197273.
SEEDS = [382,509,1469,2558,4596,5563,7410,9086,9145,19838,19923,21876,22770,28662,29143,29155,35707,43477,67505,67526,69342,71143,72062,72147,78756,90107,90583,90595,114591,134780,134865,138484,142066,142182,142527,157125,163579,173374,231671,245614,261595,261758,267775,269022,275894,284070,284541,287652,312766,315641,335327,345543,345544,346462,352207,359935,392647,392858,406015,457639,458295,458296,460619,483261,491387,507742,524083]

def exact_cover(masks, n, budget):
    eligible = [m for m in masks if m.bit_length() <= n and m != (1<<n)-1]
    rows_by_label = [0]*n
    for idx, mask in enumerate(eligible):
        bits = mask
        while bits:
            bit = bits & -bits
            rows_by_label[bit.bit_length()-1] |= 1<<idx
            bits ^= bit
    @lru_cache(4096)
    def conflicts(index):
        bits = eligible[index]
        result = 0
        while bits:
            bit = bits & -bits
            result |= rows_by_label[bit.bit_length()-1]
            bits ^= bit
        return result
    nodes = 0
    capped = False
    def visit(todo, active):
        nonlocal nodes,capped
        if not todo:return []
        if nodes >= budget:
            capped = True
            return None
        nodes += 1
        bits,choices = todo,None
        best_count = len(eligible)+1
        while bits:
            bit = bits & -bits
            options = active & rows_by_label[bit.bit_length()-1]
            count = options.bit_count()
            if count == 0:return None
            if count < best_count:choices,best_count=options,count
            bits ^= bit
        while choices and not capped:
            b=choices&-choices;idx=b.bit_length()-1
            found = visit(todo ^ eligible[idx],active & ~conflicts(idx))
            if found is not None:return [eligible[idx],*found]
            choices ^= b
        return None
    answer=visit((1<<n)-1,(1<<len(eligible))-1)
    return answer, nodes, capped

def run_derived(solver, limit, cap, output, catalog=None):
    rows = {}
    geometries = {}
    stats = {}
    for seed in SEEDS:
        chosen = [i for i in range(1,20) if seed & (1<<(i-1))]
        side = isqrt(sum(k*(k+1) for k in chosen))
        command = [solver,str(side),'2000000',*map(str,chosen)]
        log = subprocess.check_output(command, text=True).splitlines()
        if not log[0].startswith("WITNESS"):
            stats[seed] = [log[0],0]
            continue
        base=[tuple(map(int,row.split())) for row in log[1:]]
        verify(side,chosen,base)
        geometries[seed]=(side,base)
        added=0
        for s,inventory,placement in families(side,base,limit):
            key=sum(1<<(k-1) for k in inventory)
            if key not in rows:
                verify(s,inventory,placement)
                rows[key]=('seed',seed,s)
                added+=1
        stats[seed] = [log[0],added]
    if not all(seed in rows for seed in geometries):
        raise ArithmeticError('A lifted network failed to reproduce its verified seed')
    if catalog is not None:
        for (s,inv),(i,t) in r121_rows(catalog,limit).items():
            key = sum(1<<(k-1) for k in inv)
            if key not in rows:
                rows[key]=('r121',i,t)
    def recover(mask):
        origin,index,parameter=rows[mask]
        labels=[i+1 for i in range(mask.bit_length()) if mask&(1<<i)]
        if origin=='seed':
            s,base=geometries[index]
            result=next((w,boxes) for w,inv,boxes in families(s,base,limit) if tuple(labels)==inv)
        else:
            rec=catalog['records'][index];t=parameter
            arr=[]
            for base,off in zip(catalog['base'],rec['offset']):
                x,y,w,h=[a*t+b for a,b in zip(base,off)]
                arr.append((min(w,h),x,y,w,h))
            result=(catalog['period']*t+rec['residue'],arr)
        verify(result[0],labels,result[1])
        return result
    print(json.dumps(dict(inventories=len(rows),seeds=stats)),file=output,flush=True)
    for n in range(39,limit+1):
        if n%4==1:continue
        answer,nodes,truncated=exact_cover(rows,n,cap)
        row=dict(n=n,nodes=nodes,status='UNKNOWN' if truncated else 'NO_CATALOGUE_COVER')
        if answer:
            row.update(status='WITNESS',squares=[recover(m) for m in answer])
        print(json.dumps(row),file=output,flush=True)

if __name__=='__main__':
    import sys
    parser=argparse.ArgumentParser()
    parser.add_argument('solver')
    parser.add_argument('--limit',type=int,default=100)
    parser.add_argument('--nodes',type=int,default=100000)
    parser.add_argument('--with-r121',action='store_true')
    args=parser.parse_args()
    run_derived(args.solver,args.limit,args.nodes,sys.stdout,load_catalog() if args.with_r121 else None)

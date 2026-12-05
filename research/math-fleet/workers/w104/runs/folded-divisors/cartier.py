"""Recognize exact difference-polynomial divisibility by reading exponent bits LSB first."""
import argparse
from collections import deque
from functools import lru_cache
import json
from pathlib import Path

def toggle(terms,item):
    if item in terms:terms.remove(item)
    else:terms.add(item)

def derivative_support(s):
    return [i for i in range(s) if i&s==i]

def divide(poly,divisor):
    p=set(poly);quo=set();lead=max(divisor)
    while p:
        i,j=max(p)
        if i<lead[0] or j<lead[1]:raise ValueError('inexact polynomial division')
        h,k=i-lead[0],j-lead[1]
        quo.add((h,k))
        for a,b in divisor:toggle(p,(a+h,b+k))
    return quo

def canonical(rows):
    pivots={}
    for row in rows:
        while row:
            k=row.bit_length()-1
            if k not in pivots:
                pivots[k]=row;break
            row^=pivots[k]
    for k in sorted(pivots):
        pivot=pivots[k]
        for j in pivots:
            if j>k and (pivots[j]>>k)&1:pivots[j]^=pivot
    return tuple(pivots[k] for k in sorted(pivots))

def make_automaton(s,max_states=2000,full=False):
    if s<5 or s%2==0:raise ValueError('use an odd exponent at least five')
    D=set()
    for i in derivative_support(s):
        toggle(D,(i,0));toggle(D,(0,i))
    B=D if full else divide(D,{(2,0),(0,2),(1,0),(0,1)})
    lead=max(B);degree=lead[0]
    assert lead==(degree,0) and max(i+j for i,j in B)==degree
    cap=degree+1
    mon=[(i,j) for i in range(degree) for j in range(cap+1-i)]
    index={ij:k for k,ij in enumerate(mon)}
    w=len(mon)
    @lru_cache(None)
    def reduced(i,j):
        if i<degree:return 1<<index[i,j]
        out=0
        for a,b in B:
            if (a,b)!=lead:out^=reduced(i-degree+a,j+b)
        return out
    forms=[[(1,0)],[(1,0),(0,0)],[(0,1)],[(0,1),(0,0)]]
    # One binary linear map for each exponent digit and Cartier section.
    maps=[[[0]*(4*w) for _ in range(4)] for _ in range(2)]
    for bit in range(2):
        for term,poly in enumerate(forms):
            for j,(a,b) in enumerate(mon):
                for x,y in B:
                    for u,v in (poly if bit else [(0,0)]):
                        h,k=a+x+u,b+y+v
                        sec=(h%2)*2+k%2
                        maps[bit][sec][term*w+j]^=reduced(h//2,k//2)<<(term*w)
    dim=4*w
    def linear(action,row):
        r=0
        while row:
            low=row&-row
            r^=action[low.bit_length()-1];row^=low
        return r
    @lru_cache(None)
    def images(row,bit):
        return tuple(linear(action,row) for action in maps[bit])
    initial=(sum(1<<(index[0,0]+i*w) for i in range(4)),)
    queue=deque([initial]);ids={initial:0};trans=[];accept=[]
    mask=(1<<w)-1
    while queue:
        st=queue.popleft();i=ids[st]
        output=all((r^(r>>w)^(r>>(2*w))^(r>>(3*w)))&mask==0 for r in st)
        accept.append(output);edges=[]
        for bit in (0,1):
            dest=canonical(v for r in st for v in images(r,bit))
            if dest not in ids:
                if len(ids)>=max_states:raise RuntimeError(f'state cap {max_states}, ranks={sorted(set(map(len,ids)))}')
                ids[dest]=len(ids);queue.append(dest)
            edges.append(ids[dest])
        trans.append(edges)
    return dict(exponent=s,full_difference=full,coefficient_dimension=dim,states=len(ids),transition=trans,
                accepting=[i for i,a in enumerate(accept) if a],ranks=[len(k) for k in ids])

def minimize(aut):
    n=aut['states'];yes=set(aut['accepting']);rows=aut['transition']
    classes=[int(k in yes) for k in range(n)]
    while True:
        ids={};new=[]
        for i,edges in enumerate(rows):
            key=(i in yes,*(classes[x] for x in edges));new.append(ids.setdefault(key,len(ids)))
        if new==classes:break
        classes=new
    out=[None]*(1+max(classes));ends=set()
    for i,c in enumerate(classes):
        if i in yes:ends.add(c)
        out[c]=[classes[j] for j in rows[i]]
    return dict(initial=classes[0],accepting=sorted(ends),transition=out)
if __name__=='__main__':
    arg=argparse.ArgumentParser();arg.add_argument('exponent',type=int);arg.add_argument('--maximum-states',type=int,default=2000)
    arg.add_argument('--full',action='store_true',help='retain the two universal graphs in the divisor')
    opts=arg.parse_args();a=make_automaton(opts.exponent,opts.maximum_states,opts.full);a['minimal']=minimize(a)
    print(json.dumps(a,indent=2))

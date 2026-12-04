"""Search affine-square-free quotients of cubes in dimensions 2^m-1.

Vertices are F_2^m, all nonzero vectors label cube coordinates. Ordinary
non-affine C4s in this quotient are permitted. Search results require an
independent checker; no absence is interpreted as a nonexistence theorem.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json,random,time,sys

ROOT=Path(__file__).resolve().parent

def best_independent(conflict,weights,current):
    n=len(conflict);allmask=(1<<n)-1
    compat=[allmask&~(conflict[i]|(1<<i))for i in range(n)]
    best=(current.bit_count(),sum(weights[i]for i in range(n)if(current>>i)&1),current)
    def color_sort(left):
        order=[];bounds=[];color=0
        while left:
            color+=1;available=left
            while available:
                bit=available&-available;v=bit.bit_length()-1
                order.append(v);bounds.append(color)
                left^=bit;available^=bit;available&=~compat[v]
        return order,bounds
    def expand(left,take,size,weight):
        nonlocal best
        if not left:
            if(size,weight)>best[:2]:best=(size,weight,take)
            return
        order,bounds=color_sort(left)
        for pos in range(len(order)-1,-1,-1):
            if size+bounds[pos]<best[0]:return
            if size+bounds[pos]==best[0]:
                need=best[0]-size
                ws=sorted((weights[i]for i in range(n)if(left>>i)&1),reverse=True)
                if weight+sum(ws[:need])<=best[1]:return
            v=order[pos];bit=1<<v
            expand(left&compat[v],take|bit,size+1,weight+weights[v])
            left^=bit
    expand(allmask,0,0,0)
    return best

def run(q,seed):
    assert q>2 and q&(q-1)==0
    rng=random.Random(seed);adj=[0]*q
    def set_edge(x,y,on):
        if on:adj[x]|=1<<y;adj[y]|=1<<x
        else:adj[x]&=~(1<<y);adj[y]&=~(1<<x)
    edges=list(combinations(range(q),2));rng.shuffle(edges)
    for x,y in edges:
        if all(not(((adj[x]>>z)&1)and((adj[y]>>(x^y^z))&1)and((adj[z]>>(x^y^z))&1))
               for z in range(q)if z not in(x,y)):
            set_edge(x,y,True)
    steps=0;sweeps=0
    while True:
        changed=False;order=list(range(q));rng.shuffle(order)
        for v in order:
            others=[y for y in range(q)if y!=v];n=q-1
            conflict=[0]*n;current=0
            for i,y in enumerate(others):
                if(adj[v]>>y)&1:current|=1<<i
            for i,j in combinations(range(n),2):
                y,z=others[i],others[j];t=v^y^z
                if(adj[y]>>t)&1 and(adj[z]>>t)&1:
                    conflict[i]|=1<<j;conflict[j]|=1<<i
            weights=[-2*(adj[y].bit_count()-((current>>i)&1))-1 for i,y in enumerate(others)]
            optimum=best_independent(conflict,weights,current)
            old=(current.bit_count(),sum(weights[i]for i in range(n)if(current>>i)&1))
            if optimum[:2]>old:
                for i,y in enumerate(others):
                    if((optimum[2]^current)>>i)&1:set_edge(v,y,bool((optimum[2]>>i)&1))
                changed=True;steps+=1
        sweeps+=1
        if not changed:break
    degrees=[a.bit_count()for a in adj];e=sum(degrees)//2;n=q-1
    # delta = D(lift)/2^n; delta_numerator/(8q) is exact.
    numerator=4*sum(d*d for d in degrees)-8*n*e+q*n*(n-1)
    rec={'quotient_vertices':q,'cube_dimension':n,'seed':seed,'edges':e,
         'density':2*e/(q*n),'D_over_cube_vertices_numerator':numerator,
         'D_over_cube_vertices_denominator':8*q,
         'D_over_vertices_dimension_squared':numerator/(8*q*n*n),
         'degree_histogram':dict(Counter(degrees)),'steps':steps,'sweeps':sweeps}
    return rec,adj

if __name__=='__main__':
    q=int(sys.argv[1]);seeds=int(sys.argv[2]);start=time.monotonic();records=[]
    for seed in range(seeds):
        rec,adj=run(q,seed);records.append(rec)
        if seed%10==0:print(json.dumps(rec),flush=True)
        if rec['D_over_cube_vertices_numerator']>0:
            (ROOT/f'affine-q{q}-minvar-positive-D.json').write_text(json.dumps({'summary':rec,'adjacency_masks':adj},indent=2)+'\n')
            print('FOUND',json.dumps(rec),flush=True);break
        (ROOT/f'affine-q{q}-search-receipt.json').write_text(json.dumps({'seconds':time.monotonic()-start,'records':records,
            'scope':'Tested local search trajectories only; no completeness claim.'},indent=2)+'\n')
    print('seconds',time.monotonic()-start,flush=True)

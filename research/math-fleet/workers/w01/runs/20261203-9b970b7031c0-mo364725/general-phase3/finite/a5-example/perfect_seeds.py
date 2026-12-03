"""Construct group-labelled triangle trees with a surviving nontrivial finite quotient."""
from itertools import combinations, permutations
from collections import Counter
from pathlib import Path
import argparse
import json
import random

import numpy as np

from intersection import intersection, rank


class AlternatingFive:
    def __init__(self):
        self.elements = [p for p in permutations(range(5))
                         if sum(p[i] > p[j] for i in range(5) for j in range(i+1,5)) % 2 == 0]
        idx = {g:i for i,g in enumerate(self.elements)}
        self.mul = [[idx[tuple(p[q[i]] for i in range(5))] for q in self.elements] for p in self.elements]
        self.inv = [next(b for b in range(60) if self.mul[a][b] == 0) for a in range(60)]
        assert self.elements[0] == tuple(range(5))
        self.a = idx[(1,0,3,2,4)]
        self.b = idx[(2,1,4,3,0)]

    def product(self, seq):
        a = 0
        for b in seq:
            a = self.mul[a][b]
        return a


G = AlternatingFive()


def relations_graph():
    """Two mapping cylinders with caps, for a²=b³=(b⁻¹a)⁵."""
    graph = {v:{} for v in range(5)}
    def edge(i,j,value):
        assert i != j and graph.setdefault(i,{}).get(j,value) == value
        graph.setdefault(j,{})
        graph[i][j]=value
        graph[j][i]=G.inv[value]
    for i,j,x in [(0,1,0),(1,2,0),(2,0,G.a),(0,3,0),(3,4,0),(4,0,G.b)]:
        edge(i,j,x)
    generators = {'a':[0,1,2,0], 'b':[0,3,4,0]}
    generators.update({k.upper():v[::-1] for k,v in list(generators.items())})
    next_vertex = 5
    for word in ['aaBBB', 'AA'+'Ba'*5]:
        path = [z for letter in word for z in generators[letter][:-1]]
        rim = list(range(next_vertex,next_vertex+len(path)))
        cap = rim[-1]+1
        next_vertex = cap+1
        prefix = 0
        for i,p in enumerate(path):
            j=(i+1)%len(path)
            gain=graph[p][path[j]]
            edge(rim[i],p,0)
            edge(rim[i],path[j],gain)
            edge(rim[i],rim[j],gain)
            edge(cap,rim[i],prefix)
            prefix=G.mul[prefix][gain]
        assert prefix==0
    return graph


def compatible_gauge(graph, a, b):
    constraints={graph[a][b]} if b in graph[a] else set()
    for k in graph[a].keys() & graph[b].keys():
        constraints.add(G.mul[graph[a][k]][graph[k][b]])
        if len(constraints)>1:
            return None
    return next(iter(constraints)) if constraints else None


def compress(rng):
    graph = relations_graph()
    while True:
        choices=[]
        for a,b in combinations(graph,2):
            gauge=compatible_gauge(graph,a,b)
            if gauge is not None:
                # Include nonedges only if they already share a neighbour.
                common=len(graph[a].keys() & graph[b].keys())
                choices.append((rng.random()*5 + min(common,4),a,b,gauge))
        if not choices: break
        _,a,b,gauge=max(choices)
        new={k:G.mul[gauge][v] for k,v in graph[b].items() if k!=a}
        for k in list(graph[b]): del graph[k][b]
        del graph[b]
        for k,val in new.items():
            assert k!=a and graph[a].get(k,val)==val
            graph[a][k]=val
            graph[k][a]=G.inv[val]
    vertices=sorted(graph)
    mat=[[graph[a].get(b) if a!=b else 0 for b in vertices] for a in vertices]
    # Each new gain matches a known two-edge path. This adds a filled triangle.
    while True:
        choices=[]
        for i,j in combinations(range(len(vertices)),2):
            if mat[i][j] is None:
                gains=[G.mul[mat[i][k]][mat[k][j]] for k in range(len(vertices))
                       if mat[i][k] is not None and mat[k][j] is not None]
                counts=Counter(gains)
                if counts:
                    q=max(counts,key=lambda g:(counts[g],rng.random()))
                    choices.append((counts[q]+rng.random(),i,j,q))
        if not choices: break
        _,i,j,q=max(choices)
        mat[i][j]=q;mat[j][i]=G.inv[q]
    assert all(x is not None for r in mat for x in r)
    return mat


def triangles_columns(m, triangles):
    edgepos={edge:i for i,edge in enumerate(combinations(range(1,m),2))}
    table=np.zeros((len(edgepos),len(triangles)),dtype=np.int64)
    for j,t in enumerate(triangles):
        for k in range(3):
            edge=t[:k]+t[k+1:]
            if 0 not in edge: table[edgepos[edge],j]=(-1)**k
    return table


def unit_basis(matrix, rng):
    h,w=matrix.shape
    used=list(range(w)); table=matrix.copy()
    for k in range(h):
        sub=table[k:,k:]
        units=np.abs(sub)==1
        avail=np.flatnonzero(np.any(units,axis=0))
        if not len(avail): return None
        weights=np.count_nonzero(sub[:,avail],axis=0)
        jj=int(rng.choice(avail[weights==weights.min()]))
        ii=int(rng.choice(np.flatnonzero(units[:,jj])))
        i,j=k+ii,k+jj
        table[[k,i]]=table[[i,k]]
        table[:,[k,j]]=table[:,[j,k]]
        used[k],used[j]=used[j],used[k]
        block=table[k+1:,k+1:]
        block-=table[k+1:,k,None]*int(table[k,k])*table[k,k+1:]
        if np.max(np.abs(block),initial=0)>10**6: return None
    return used[:h]


def closure(triangles, tet_ridges, initial, rng):
    present=set(initial)
    steps=[]
    while True:
        choices=[]
        for j,mask in enumerate(tet_ridges):
            not_present=[i for i in mask if i not in present]
            if len(not_present)==1: choices.append((j,not_present[0]))
        if not choices: break
        j,i=rng.choice(choices); steps.append((j,i)); present.add(i)
    return steps,sorted(set(range(len(triangles)))-present)


def minimize(gains, rng):
    while True:
        m=len(gains)
        vertices=list(range(m));rng.shuffle(vertices)
        for v in vertices:
            small=[[gains[i][j] for j in range(m) if j!=v] for i in range(m) if i!=v]
            flat=[t for t in combinations(range(m-1),3)
                  if G.mul[small[t[0]][t[1]]][small[t[1]][t[2]]]==small[t[0]][t[2]]]
            if len(flat)==(m-1)*(m-2)*(m-3)//6:
                continue
            table=triangles_columns(m-1,flat)
            if all(rank(table,p)==table.shape[0] for p in (2,3)):
                gains=small
                break
        else:
            return gains


def build(seed, repetitions, destination, minimize_vertices=False):
    rng=random.Random(seed)
    counts=Counter()
    for iteration in range(repetitions):
        gains=compress(rng)
        if minimize_vertices: gains=minimize(gains,rng)
        m=len(gains)
        tris=list(combinations(range(m),3));tets=list(combinations(range(m),4))
        idx={s:i for i,s in enumerate(tris)}
        flat=[i for i,(a,b,c) in enumerate(tris) if G.mul[gains[a][b]][gains[b][c]]==gains[a][c]]
        assert len(flat)<len(tris)
        counts[f'vertex_count_{m}']+=1
        flatset=set(flat)
        mat=triangles_columns(m,[tris[i] for i in flat])
        B=next((b for _ in range(12) if (b:=unit_basis(mat,rng)) is not None), None)
        if B is None:
            counts['no_unit_witness']+=1
            continue
        base=[flat[b] for b in B]
        tet_ridges=[[idx[t[:k]+t[k+1:]] for k in range(4)] for t in tets]
        steps,missing=closure(tris,tet_ridges,base,rng)
        assert set(range(len(tris)))-set(missing)<=flatset and len(missing)>0
        if not steps: counts['dimension_two']+=1;continue
        counts['dimension_three']+=1
        row={f:i for i,f in enumerate(missing)}
        rel=np.zeros((len(row),len(tets)),dtype=np.int16)
        for j,faces in enumerate(tet_ridges):
            for k,f in enumerate(faces):
                if f in row:rel[row[f],j]=(-1)**k
        result=intersection(rel)
        print('witness',iteration,m,len(base),len(flat),len(steps),len(missing),result['size'],result['greedy_size'],flush=True)
        if result['cut']:counts['counterexample']+=1
        else: counts['common_basis']+=1
        example={'seed':seed,'iteration':iteration,'m':m,'triangles_order':'lexicographic on range(m)',
                 'tetrahedra_order':'lexicographic on range(m)','edge_gains':gains,
                 'permutation_table':'lexicographic even permutations of range(5); multiplication by composition',
                 'initial_integral_two_tree':base,'elementary_expansions':steps,'missing':missing,
                 'relative_rank':len(missing),'matroid_intersection':result}
        (destination/f"example-{seed}-{iteration}.json").write_text(json.dumps(example,separators=(',',':'))+'\n')
        if result['cut']: break
    print(dict(counts),flush=True)


if __name__ == '__main__':
    p=argparse.ArgumentParser();p.add_argument('--seed',type=int,default=364725)
    p.add_argument('--iterations',type=int,default=1);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--minimize',action='store_true')
    a=p.parse_args();build(a.seed,a.iterations,a.out,a.minimize)

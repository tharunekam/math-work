"""Integral-acyclic four-complexes from two adjacent puncture spheres.

The right hand side is a triangulated mapping cylinder of a (5,b) theta
map with an unsubdivided outer theta, twice one-point-suspended. Glue this
to an adjacent pair of physical holes of the cyclic index-three carrier.
"""
from itertools import combinations, permutations
import hashlib
import json
import random
from puncture_unit_rows import cyclic_three, members, mask, incidence, oriented_boundary

from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "nine-vertex-peeling"))
from five_set_exchanges_29 import matrix, inverse, binary_rows, boundary

def theta_mapping_collar(degree):
    assert degree in (-3,-2,2,3)
    # Source theta has two positively oriented loops (0,1,2) and (0,1,3),
    # sharing the edge 0->1. Target is a disjoint three-vertex circle.
    target = [4,5,6]
    fine = {v:7+v for v in range(4)}
    next_vertex=11
    target_vertex={fine[0]:0,fine[1]:1}
    long=3*abs(degree)-1 if degree>0 else 3*abs(degree)+1
    signed_length=(1 if degree>0 else -1)
    routes=[(0,1,1),(1,2,7),(2,0,7),(1,3,signed_length*(long//2)),
            (3,0,signed_length*(long-long//2))]
    triangles=[]
    finest=[]
    for u,v,steps in routes:
        start=fine[u]
        chain=[start]+list(range(next_vertex,next_vertex+abs(steps)-1))+[fine[v]]
        next_vertex+=abs(steps)-1
        pos=target_vertex[start]
        for i,w in enumerate(chain):
            f=(pos+i*(1 if steps>0 else -1))%3
            assert target_vertex.get(w,f)==f
            target_vertex[w]=f
        triangles.append((u,v,chain[-1]))
        for x,y in zip(chain,chain[1:]):
            triangles.append((u,x,y))
            finest.append((x,y))
    # Private central vertex for each fine edge avoids identifying distinct
    # prism triangles near a branch of the graph map.
    for x,y in finest:
        a,b = target[target_vertex[x]],target[target_vertex[y]]
        assert a!=b
        c=next_vertex
        next_vertex+=1
        for edge in ((x,y),(y,b),(b,a),(a,x)):
            triangles.append((*edge,c))
    assert len(set(map(mask,triangles)))==len(triangles)
    assert all(len(set(t))==3 for t in triangles)
    # Double one-point suspension at the shared vertex 0. Outer hole
    # labels now are (0,1,2,3,4) and (0,1,2,3,5) in compatible orders.
    tops=[]
    for t in triangles:
        r=tuple(x+2 for x in t if x!=0)
        if 0 in t: tops.append(mask((*r,0,1,2)))
        else:
            for i,j in combinations(range(3),2): tops.append(mask((*r,i,j)))
    assert len(set(tops))==len(tops)
    return sorted(tops)

def adjacent_holes():
    F,reps=cyclic_three()
    R,A=matrix(F)
    selected=binary_rows(A)
    det,inv=inverse([A[i] for i in selected]); assert abs(det)==3
    for t in reps:
        j=F.index(t)
        for h in combinations(range(8),5):
            s=mask(h); S=boundary(s)
            if s in F or (t&s).bit_count()!=4 or not S.keys()<=set(R): continue
            x=[sum(a*S.get(R[i],0) for a,i in zip(row,selected)) for row in inv]
            assert all(sum(a*b for a,b in zip(row,x))==S.get(r,0) for r,row in zip(R,A))
            coefficient=3*x[j]
            assert coefficient.denominator==1 and abs(coefficient) in (1,2)
            yield t,s,int(coefficient)

def parity(values):
    return (-1)**sum(x>y for i,x in enumerate(values) for y in values[i+1:])

def glued(t,s,a,permutation):
    common=[members(t&s)[i] for i in permutation]
    t_unique=members(t^(t&s))[0]
    s_unique=members(s^(t&s))[0]
    et=parity(common+[t_unique]); es=parity(common+[s_unique])
    degree=(2 if abs(a)==1 else 3)*(1 if et*es*a>0 else -1)
    attaching_det=3*et*degree-5*a*es
    assert abs(attaching_det)==1
    right=theta_mapping_collar(degree)
    v=max(right).bit_length()
    relabel=common+[t_unique,s_unique]+list(range(8,8+v-6))
    F,_=cyclic_three()
    tops=sorted([f for f in F if f!=t]+[mask(relabel[u] for u in members(g)) for g in right])
    assert len(set(tops))==len(tops)
    # The right-hand restriction on the six seam vertices must be exactly
    # the two strict simplex boundaries, including all of their subfaces.
    face=lambda m,g: m&g==m
    for m in range(64):
        assert any(face(m,g) for g in right)==any(face(m,k) and m!=k for k in (31,47))
    return tops,degree,attaching_det

def interval_chart(tops,apex,seed):
    R=incidence(tops)
    R={r:v for r,v in R.items() if apex is None or not (r>>apex)&1}
    order=sorted(R)
    if seed: random.Random(seed).shuffle(order)
    n=len(tops)
    # Build a binary-independent selection of real rows. Physical rows with
    # few incidences give a fast integer determinant replay.
    order.sort(key=lambda r:len(R[r]))
    piv={}; keep=[]
    for r in order:
        w=sum(1<<j for j,x in R[r])
        while w:
            low=w&-w
            if low not in piv:
                piv[low]=w
                keep.append(r)
                break
            w^=piv[low]
    if len(keep)!=n: return None
    return keep

def integer_unit(tops,rows):
    # Preserve the complete selected incidence. Eliminate signed unit
    # entries; only abort a trial if the residual has no usable unit entry.
    incidence_matrix=incidence(tops)
    active=[dict(incidence_matrix[r]) for r in rows]
    while active:
        found=None
        for i,row in enumerate(active):
            if len(row)<=2:
                j=next((j for j,v in row.items() if abs(v)==1),None)
                if j is not None:
                    found=(i,j)
                    break
        if found is None:
            for i,row in enumerate(active):
                j=next((j for j,v in row.items() if abs(v)==1),None)
                if j is not None:
                    found=(i,j)
                    break
        if found is None:
            if len(active)==2 and len(active[0])==len(active[1])==2:
                i,j=active[0];return abs(active[0][i]*active[1][j]-active[0][j]*active[1][i])==1
            return False
        i,j=found
        row=active.pop(i);unit=row.pop(j)
        for other in active:
            factor=other.pop(j,0)*unit
            if factor:
                for u,x in row.items():
                    z=other.get(u,0)-x*factor
                    if z:other[u]=z
                    else:other.pop(u,None)
    return True

def main():
    holes=list(adjacent_holes())
    print("adjacent C7 puncture representatives",holes,flush=True)
    for t,s,a in holes:
        for perm in permutations(range(4)):
            T,b,d=glued(t,s,a,perm)
            for apex in range(max(T).bit_length()):
                for seed in range(2):
                    keep=interval_chart(T,apex,seed)
                    if keep and integer_unit(T,keep):
                        raw=",".join(map(str,keep)).encode()
                        result=dict(first=t,second=s,index=a,permutation=perm,degree=b,
                                    attaching=d,vertices=max(T).bit_length(),tops=len(T),
                                    apex=apex,seed=seed,physical_rows_sha256=hashlib.sha256(raw).hexdigest())
                        print(json.dumps(result,separators=(",",":")),flush=True)
                        break
                else:continue
                break
            else: raise RuntimeError(("no physical unit found",t,s,perm))
if __name__=="__main__":
    main()

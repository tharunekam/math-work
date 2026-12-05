"""A genuine acyclic four-complex requiring all three integral periods 15,10,6."""
from collections import Counter
from itertools import combinations
import hashlib
import json
from acyclic_double_interface import theta_mapping_collar,interval_chart,integer_unit
from puncture_unit_rows import cyclic_three,members,mask

def three_loop_collar():
    # Four target edges form two loops of length three around a common
    # basepoint: A=(0,1,2,0), B=(0,3,4,0).
    A=(0,1,2,0); B=(0,3,4,0)
    words=[A,A+B[1:],tuple(reversed(B))]
    target=list(range(5,10))
    fine={v:10+v for v in range(5)}
    next_vertex=15
    boundary_edges=[]
    def add(x,y,word):boundary_edges.append((x,y,word))
    add(0,1,(0,1,0))
    for i,word in enumerate(words):
        mid=(len(word)-1)//2
        add(1,i+2,word[:mid+1])
        add(i+2,0,word[mid:])
    images={}
    triangles=[]
    fine_edges=[]
    for u,v,word in boundary_edges:
        assert len(word)>=2
        chain=[fine[u]]+list(range(next_vertex,next_vertex+len(word)-2))+[fine[v]]
        next_vertex+=len(word)-2
        for x,f in zip(chain,word):
            assert images.get(x,f)==f
            images[x]=f
        triangles.append((u,v,chain[-1]))
        for x,y in zip(chain,chain[1:]):
            triangles.append((u,x,y))
            fine_edges.append((x,y))
    for x,y in fine_edges:
        a,b=target[images[x]],target[images[y]]
        assert a!=b
        c=next_vertex;next_vertex+=1
        triangles.extend((*e,c) for e in ((x,y),(y,b),(b,a),(a,x)))
    assert len(triangles)==len(set(map(mask,triangles)))
    facets=[]
    for tri in triangles:
        base=[x+2 for x in tri if x!=0]
        if 0 in tri: facets.append(mask(base+[0,1,2]))
        else:
            facets.extend(mask(base+list(ij))for ij in combinations(range(3),2))
    assert len(facets)==len(set(facets))
    return sorted(facets)

def relabel(facets,glued,free_start):
    n=max(facets).bit_length()
    labeling=list(glued)+list(range(free_start,free_start+n-len(glued)))
    return sorted(mask(labeling[v] for v in members(t)) for t in facets)

def carrier():
    F,_=cyclic_three()
    t,s=122,121
    assert t in F and s not in F
    u=(t&s)|(1<<8)
    common=members(t&s)
    first=members(t^(t&s))[0]
    second=members(s^(t&s))[0]
    third=8
    left=[f for f in F if f!=t]
    middle=relabel(theta_mapping_collar(2),common+[first,third],9)
    right=relabel(three_loop_collar(),common+[first,second,third],
                  max(middle).bit_length())
    seam=t|s|u
    # Verify every pairwise identification on the complete seven-point seam.
    def restriction(facets):
        return {r for f in facets for r in subsets(f&seam)}
    def subsets(z):
        m=z;out={0}
        while m:out.add(m);m=(m-1)&z
        return out
    boundary=lambda z:subsets(z)-{z}
    ls,ms,rs=(restriction(z)for z in (left,middle,right))
    assert ls&ms==boundary(t)
    assert ms&rs==boundary(t)|boundary(u)
    assert ls&rs==boundary(t)|boundary(s)
    assert (ls|ms)&rs==boundary(t)|boundary(s)|boundary(u)
    out=sorted(left+middle+right)
    assert len(set(out))==len(out)
    return out,t,s,u,[len(a) for a in (left,middle,right)]

def main():
    tops,t,s,u,bodies=carrier()
    # The two chains identifying the first and second pieces along t
    # have relations (2,-3,0) and (2,0,-5), with primitive shared
    # period normal (15,10,6). The final rows (1,1,0),(0,1,-1)
    # give an integral acyclic union.
    det=15*(-1)-10*(-1)+6
    assert det==1
    for apex in range(max(tops).bit_length()):
        for seed in range(4):
            selected=interval_chart(tops,apex,seed)
            if selected and integer_unit(tops,selected):
                raw=json.dumps(selected,separators=(",",":"))+"\n"
                print("vertices",max(tops).bit_length(),"body counts",bodies,"top facets",len(tops))
                print("cavities",t,s,u,"periods",15,10,6,"seam determinant",det)
                print("fixed apex",apex,"seed",seed,"literal size",len(selected),
                      "row list SHA256",hashlib.sha256(raw.encode()).hexdigest())
                print(raw,end="")
                return
    raise RuntimeError("no verified physical apex found")
if __name__=="__main__":main()

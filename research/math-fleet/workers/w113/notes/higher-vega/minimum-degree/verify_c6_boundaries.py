"""Exact interval proof for the symmetric C6 profile and complete quotient map audit."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json

class I:
    def __init__(self,a,b=None):
        self.lo,self.hi=a,a if b is None else b
    def __add__(self,b):
        b=interval(b);return I(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,b):return self + -interval(b)
    def __rsub__(self,b):return interval(b) + -self
    def __mul__(self,b):
        b=interval(b)
        ends=[x*y for x,y in product((self.lo,self.hi),(b.lo,b.hi))]
        return I(min(ends),max(ends))
    __rmul__=__mul__

def interval(a):return a if isinstance(a,I) else I(a)

def verify_bounds():
    budget=F(199,10000)
    checked=Counter()
    leaves=[]
    def walk(t,beta,depth):
        x=F(1,3)-2*t
        M=F(1,6)+2*t
        T=2*t*beta
        # Natural interval evaluations of the four proved original energy functions.
        A=F(3,4)*t*x*beta+F(5,16)*x*x
        B=F(1,6)*t*(3-beta)
        c_basic=t*t+F(1,144)+t*I(max(0,(M-T).lo),max(0,(M-T).hi))
        scores=[(A.hi,"sparse_X_pair"),(B.hi,"two_matching_diagonals"),(c_basic.hi,"trimmed_neighborhoods")]
        if T.lo>=M.hi:
            f1=F(1,8)*T*(2*M-T)
            f2=2*t*t+t*M-2*t*T+F(1,4)*T*T
            scores.append((max(f1.hi,f2.hi),"paired_neighborhood_edges"))
        upper,kind=min(scores)
        if upper<=budget:
            checked[kind]+=1
            leaves.append([str(t.lo),str(t.hi),str(beta.lo),str(beta.hi),kind,str(upper)])
            return
        assert depth<42,(t.lo,t.hi,beta.lo,beta.hi,upper)
        if (t.hi-t.lo)*36 >= beta.hi-beta.lo:
            mid=(t.lo+t.hi)/2
            walk(I(t.lo,mid),beta,depth+1);walk(I(mid,t.hi),beta,depth+1)
        else:
            mid=(beta.lo+beta.hi)/2
            walk(t,I(beta.lo,mid),depth+1);walk(t,I(mid,beta.hi),depth+1)
    walk(I(F(1,9),F(1,6)),I(F(0),F(2)),0)
    exact_ledger=json.dumps(leaves,separators=(",",":")).encode()
    return {"rectangle":[["1/9","1/6"],["0","2"]],"budget":str(budget),"half_families":dict(checked),
            "rectangles":len(leaves),"closed_rectangle_ledger_sha256":sha256(exact_ledger).hexdigest(),
            "max_envelope":str(max(F(row[-1]) for row in leaves))}

def verify_maps():
    p=Path(__file__).with_name("c6-type-maps.json")
    data=json.loads(p.read_bytes())
    def v13(i,j):
        if i>j:return v13(j,i)
        if j<5:return 2<=j-i<=3
        if i<5:return j-5 in (i//2,3+i//2)
        i,j=i-5,j-5
        if j<6:return j-i in (1,5)
        if i<6:return j==6+i%2
        return i!=j
    def type_edge(i,j):
        if i>j:return type_edge(j,i)
        a,b=i//3,j//3;r,s=i%3,j%3
        return (a==0 and b==1) or (a<2 and b==2 and r==s) or (a==b==2 and r!=s)
    assert data["edges"]==[sum(1<<j for j in range(9) if type_edge(i,j)) for i in range(9)]
    assert data["host_rows"]==[sum(1<<j for j in range(13) if v13(i,j)) for i in range(13)]
    edge={(i,j) for i,j in combinations(range(9),2) if type_edge(i,j)}
    tris=[(i,3+i,6+i) for i in range(3)]+[(6,7,8)]
    assert {t for t in combinations(range(9),3) if all(tuple(sorted(e)) in edge for e in combinations(t,2))}==set(tris)
    assert len(data["maps"])==81
    checks=0
    for code,mapping in enumerate(data["maps"]):
        assert len(mapping)==9 and all(0<=v<13 for v in mapping)
        k=code;surviving=set(edge)
        for tri in tris:
            v,rem=divmod(k,3)
            surviving.remove(tuple(sorted((tri[rem],tri[(rem+1)%3]))));k=v
        for a,b in surviving:assert v13(mapping[a],mapping[b])
        checks+=len(surviving)
    return {"maps":len(data["maps"]),"type_graph_edges":len(edge),"verified_mapped_edges":checks,
            "maximal_completion_canonical_image":data["maps"][0],"packet_sha256":sha256(p.read_bytes()).hexdigest()}

def verify_rigid_quotient():
    V=range(12)
    rows=[240,808,3096,198,773,3075,1289,2569,2130,1170,612,420]
    edge=lambda i,j: (rows[i]>>j)&1
    pairs=[((i,3+i),(6+2*i,7+2*i)) for i in range(3)]
    for a,b in pairs:
        assert all(edge(i,j) for i,j in product(a,b))
        assert not edge(*a) and not edge(*b)
    assert all(edge(i,j)==edge(j,i) for i in V for j in V)
    assert sum(r.bit_count() for r in rows)==48
    assert not any(edge(i,j) and edge(i,k) and edge(j,k) for i,j,k in combinations(V,3))
    half_components=[]
    for side in (0,1):
        heavy=[u for pair in pairs for u in pair[side]]
        light=pairs[0][1-side]
        matching=[u for pair in pairs[1:] for u in pair[side]]
        assert all(not edge(i,j) for i,j in product(matching,light))
        assert all(sum(edge(i,j) for j in matching)==1 for i in matching)
        assert all(sum(edge(i,j) for j in heavy)==2 for i in heavy)
        half_components.append(matching)
    cuts=[]
    for a in combinations(range(6),3):
        if any(edge(i,j) for i,j in combinations(a,2)):continue
        for b in combinations(range(6,12),3):
            if any(edge(i,j) for i,j in combinations(b,2)):continue
            assert sum(edge(i,j) for i,j in product(a,b))==3
            cuts.append([a,b])
    assert len(cuts)==4
    return {"original_edge_count":24,"alternating_witnesses":4,"matching_choices":half_components,
            "balance_point":"1/9","maximum_of_minimum":"1/54"}

if __name__=="__main__":
    print(json.dumps({"balanced":verify_bounds(),"homomorphisms":verify_maps(),"biregular":verify_rigid_quotient()},indent=2))

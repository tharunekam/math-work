"""Invariant factors of the simultaneous geometric elliptic pullback on integral cycles."""
import sympy as s
from sympy.matrices.normalforms import smith_normal_form
from pathlib import Path
import json
base=Path(__file__).resolve().parent
raw=json.loads((base/'geometric_halves.json').read_text())
from itertools import combinations
rows=[]
for w in raw['schreier_words']:
    cols=[]
    for I in combinations(range(6),2):
        remain=sorted(set(range(6)).difference(I))
        shifts=dict(zip(remain,((0,0),(1,0),(1,1),(0,1))))
        a=b=0;sg=1
        for k in w:
            if k in shifts:
                x,y=shifts[k];a+=sg*x;b+=sg*y;sg=-sg
        assert sg==1 and a%2==0 and b%2==0
        cols.extend([a//2,b//2])
    rows.append(cols)
z=smith_normal_form(s.Matrix(rows),domain=s.ZZ)
diag=[abs(int(z[i,i])) for i in range(30)]
print('INVARIANT FACTORS',diag)
(base/'halves_smith.json').write_text(json.dumps(dict(invariant_factors=diag),indent=2)+'\n')
# Model the next simultaneous halving on the connected geometric pullback
# of [2] from the product. Its period lattice is (L intersection 2Z^30)/2.
def r2(x):return sum((int(v)%2)<<j for j,v in enumerate(x))
def row_basis(rows):
    piv={}
    for x in rows:
        while x and (i:=x.bit_length()-1) in piv:x^=piv[i]
        if x:piv[x.bit_length()-1]=x
    return len(piv)
def half_rows(L):
    piv={};relations=[]
    for j,row in enumerate(L):
        b=r2(row);mask=1<<j
        while b and (k:=b.bit_length()-1) in piv:
            z,rr=piv[k];b^=z;mask^=rr
        if b:piv[b.bit_length()-1]=b,mask
        else:relations.append(mask)
    out=list(L)
    for mask in relations:
        u=[sum(L[k][i] for k in range(len(L)) if mask>>k&1) for i in range(30)]
        assert all(t%2==0 for t in u);out.append([t//2 for t in u])
    return out
def projected(R):
    from itertools import permutations
    pp=list(combinations(range(6),2));mk=[]
    for I in pp:
        oth=sorted(set(range(6))-set(I))
        for j in range(1,4):
            B=(oth[0],oth[j]);C=tuple(sorted(set(oth).difference(B)));mk.append((I,tuple(sorted((B,C)))))
    def isfive(g):
        a=next((i for i in range(6) if g[i]!=i),None)
        if a is None:return False
        i=g[a];k=1
        while i!=a:i=g[i];k+=1
        return k==5
    def pm(g,P):
        i,bc=P
        def f(q):return tuple(sorted(g[t] for t in q))
        return f(i),tuple(sorted(f(u) for u in bc))
    five=[g for g in permutations(range(6)) if isfive(g)]
    srcs=[[mk.index(pm(g,m)) for g in five] for m in mk]
    result=[]
    for row in R:
        bits=[]
        for x,y in zip(row[::2],row[1::2]):bits.extend([y%2,(x+y)%2,x%2])
        result.append(sum((sum(bits[k] for k in ss)%2)<<i for i,ss in enumerate(srcs)))
    return row_basis(result)
r1=half_rows(rows);r2s=half_rows(r1)
dims=[(row_basis([r2(x) for x in u]),projected(u)) for u in [rows,r1,r2s]]
print("SUCCESSIVE (ALL, STEINBERG) RANKS",dims)
(base/'halves_smith.json').write_text(json.dumps(dict(invariant_factors=diag,successive_halving_dimensions=dims),indent=2)+'\n')

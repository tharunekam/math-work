"""Check the unrestricted cubic identity, acyclic heavy-pair certificates and finite-length constants."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import argparse
import hashlib
import json

def sinks(mask, rows):
    order=[]
    while mask:
        sink=next((i for i in range(len(rows)) if mask>>i&1 and not (rows[i]&mask)),None)
        if sink is None: return None
        order.append(sink)
        mask ^= 1<<sink
    return order

def algebra():
    # Every difference below has degree at most three in each variable.
    # Four distinct grid values per variable therefore determine the polynomial.
    grid=[F(t) for t in range(4)]
    for a,c,e,w in product(grid,repeat=4):
        h=1-c
        t=e-w
        assert 27*h*h*(w*e*e+a*t**3-c*e**3)==(27*a*h*h-4)*t**3+(2*t-3*h*e)**2*(t+3*h*e)
    for d,u,v in product(grid,repeat=3):
        s=u+v
        assert 27*s*s*(s-2*d)+32*d**3==(3*s-4*d)**2*(3*s+2*d)
        assert 4*u*v*(s-2*d)==s*s*(s-2*d)+(u-v)**2*(2*d-s)
    for d,q in product(grid,repeat=2):
        t=q-d/2
        assert F(3,8)*q**3+d*q*(d-q)-F(19,64)*d**3==t*((9*d-7*t)**2+59*t*t)/288
    for a,b,u,v,M2 in product(grid,repeat=5):
        c=1-a-b
        # The mass constraint has already been imposed.
        D=1-(a**3+b**3+c**3)-3*M2+3*u*v*(2*c-u-v)
        V=M2-F(2,3)*(a*b+b*c+c*a+u*v)+F(1,9)
        assert F(5,9)-D==3*(V+(a-F(1,3))*(b-F(1,3))*(c-F(1,3))+u*v*(F(2,3)-2*c+u+v))
        t=F(1,3)-c
        assert (a-F(1,3))*(b-F(1,3))*(c-F(1,3))==((a-b)**2*t-t**3)/4

def main():
    p=argparse.ArgumentParser()
    for name in ('ordinary','orientations','orders'):p.add_argument(name,type=Path)
    args=p.parse_args()
    skeletons=args.ordinary.read_text().splitlines()
    full=(1<<15)-1
    counts=Counter()
    orders=[]
    triples=list(combinations(range(15),3))
    monomials=list(combinations_with_replacement(range(15),3))
    compared=0
    for num,line in enumerate(args.orientations.read_text().splitlines()):
        ix,*rows=map(int,line.split())
        def arc(i,j):return rows[i]>>j&1
        blank=[sum(1<<j for j in range(15) if not(arc(i,j) or arc(j,i))) for i in range(15)]
        u,v=(i for i,s in enumerate(blank) if s.bit_count()==4)
        if not arc(u,v):u,v=v,u
        assert arc(u,v) and not arc(v,u)
        C=blank[u]|blank[v]
        A=next(s for s in blank if not s&C)
        B=full^A^C
        assert A.bit_count()==B.bit_count()==C.bit_count()==5
        group=[next(k for k,g in enumerate([A,B,C]) if g>>i&1) for i in range(15)]
        assert all(blank[i]==([A,B,C][group[i]]^((1<<v) if i==u else (1<<u) if i==v else 0)) for i in range(15))
        for i,j in combinations_with_replacement(range(15),2):
            assert arc(i,j)+arc(j,i)==int(group[i]!=group[j])+int({i,j}=={u,v})
        edges={t for t,bit in zip(triples,skeletons[ix],strict=True) if bit=="1"}
        # Coefficients of 1−sum block cubes−3 sum_i x_i out_i²+3uv(2c−u−v).
        # Everything is homogenized by the cube of the total weight, so
        # agreement on every degree-three monomial is an exact formal identity.
        for t in monomials:
            i,j,k=t
            multiplicity=1 if i==k else 3 if i==j or j==k else 6
            oracle=6*(t in edges)
            if i==j!=k:oracle+=3*arc(i,k)
            if i!=j==k:oracle+=3*arc(j,i)
            base=multiplicity*(1-int(group[i]==group[j]==group[k]))
            for source in set(t):
                others=list(t);others.remove(source)
                l,m=others
                base-=3*(1+int(l!=m))*arc(source,l)*arc(source,m)
            if u in t and v in t:
                others=list(t);others.remove(u);others.remove(v)
                source=others[0]
                base+=3*(2*int(group[source]==2)-int(source==u)-int(source==v))
            assert oracle==base,(num,t,oracle,base)
        compared+=len(monomials)
        ab,ac,bc=[sinks(mask,rows) for mask in [A|B,A|C,B|C]]
        assert ab and (ac or bc)
        before=rows.copy();before[u]^=1<<v
        before_all=all(sinks(mask,before) for mask in [A|B,A|C,B|C])
        counts['both_orders' if ac and bc else 'one_order']+=1
        counts['before_all_orders']+=bool(before_all)
        orders.append(dict(orientation=num,ordinary=ix,tail=u,head=v,blocks=[A,B,C],AB=ab,AC=ac,BC=bc))
    args.orders.write_text(json.dumps(orders,separators=(',',':'))+'\n')
    algebra()
    chain=[F(k,1000) for k in [100000,961,607,505,458,431,413,401,392,385,379]]
    assert all(27*a*(1-b)**2>=4 for a,b in zip(chain,chain[1:]))
    assert chain[-1]>=F(3,8)
    gap=F(19,64)-F(8,27)
    assert gap==F(1,1728)
    digest=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
    print(json.dumps(dict(input_sha256={p.name:digest(p) for p in [args.ordinary,args.orientations]},
        orders_sha256=digest(args.orders),orientations=len(orders),cubic_coefficients=compared,pair_coefficients=len(orders)*120,
        algebraic_identities_verified=6,monotone_constants_thousandths=[int(1000*x) for x in chain],heavy_margin=str(gap),**dict(counts)),indent=2))
if __name__=='__main__':main()

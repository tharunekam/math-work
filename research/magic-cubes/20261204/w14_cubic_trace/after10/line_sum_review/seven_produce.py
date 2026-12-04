"""Build certificates for the two shapes of a pair of omitted cells."""
from itertools import permutations, combinations, product
from math import lcm
from pathlib import Path
from sympy import Matrix

unit=tuple(range(7))
shapes={'A':(7,8),'S':(4,8)}
Group=[tuple((3*c[j]+r[i] if tr else 3*r[i]+c[j]) for i,j in product(range(3),repeat=2))
       for r,c,tr in product(permutations(range(3)),permutations(range(3)),(False,True))]


def action(holes):
    old=sorted(set(range(9))-set(holes))
    return [tuple(old.index(h[i]) for i in old) for h in Group if {h[i] for i in holes}==set(holes)]


def compose(a,b):
    return tuple(a[i] for i in b)


def representatives(left,right):
    rem=set(permutations(unit))
    answer=[]
    while rem:
        g=next(iter(rem))
        orbit={compose(compose(l,g),r) for l in left for r in right}
        rem-=orbit
        answer.append(min(orbit))
    return sorted(answer)


def relations(shape,g,start):
    holes=shapes[shape]
    old=iter(g)
    v=[start+holes.index(j) if j in holes else next(old) for j in range(9)]
    return [[int(i in v[:3])-int(i in other) for i in range(11)]
            for other in (v[3:6],v[6:9],v[0::3],v[1::3])]


def witness(basis):
    vals=[tuple(b[i] for b in basis) for i in range(11)]
    for i,j in combinations(range(11),2):
        if vals[i]==vals[j]:
            return [int(k==i)-int(k==j) for k in range(11)]
    halfs={tuple(2*x for x in v):i for i,v in enumerate(vals)}
    for i,j in combinations(range(11),2):
        mid=halfs.get(tuple(x+y for x,y in zip(vals[i],vals[j])))
        if mid is not None:
            return [int(k==i)+int(k==j)-2*int(k==mid) for k in range(11)]


def main():
    out=[]
    for shape in ('AA','AS','SS'):
        left,right=(action(shapes[s]) for s in shape)
        for g in representatives(left,right):
            if shape[0]==shape[1] and g in left:
                continue
            if shape=='AA' and g==(0,1,2,3,5,4,6):
                continue
            m=Matrix(relations(shape[0],unit,7)+relations(shape[1],g,9))
            w=witness(m.nullspace())
            sol,free=m.T.gauss_jordan_solve(Matrix(w))
            sol=sol.subs({a:0 for a in free})
            den=lcm(*(int(a.q) for a in sol))
            out.append(' '.join([shape,''.join(map(str,g))]+[str(int(x*den)) for x in sol]))
    Path(__file__).with_name('seven_certificates.txt').write_text('\n'.join(out)+'\n')


if __name__=='__main__':
    main()

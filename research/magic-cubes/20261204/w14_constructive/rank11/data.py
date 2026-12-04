"""Cubic descent on the published weighted subgroup and an exact index for its kernel."""
from fractions import Fraction as F
from pathlib import Path
import json
from sympy import Matrix,GF,factorint,primerange
from sympy.polys.matrices import DomainMatrix
from sympy.matrices.normalforms import hermite_normal_form
here=Path(__file__).resolve().parent
j=json.loads((here.parent.parent/'root/elkies_rogers_rank11.json').read_text());d=int(j['d'])
G=[(4*F(x),8*F(y)+4) for x,y in j['points']];T=(F(0),F(4*d));ps=sorted(factorint(d))
assert all(y*y==x**3+16*d*d for x,y in G+[T])
def val(q):
    n=abs(q.numerator);z=q.denominator;f=factorint(n);h=factorint(z)
    v={p:(f.get(p,0)-h.get(p,0))%3 for p in set(f)|set(h)}
    assert all(p in ps for p,e in v.items() if e)
    return [int(v.get(p,0)) for p in ps]
vals=[val(y+4*d) for x,y in G+[T]]
M=Matrix(vals).T
def modmatrix(a):return DomainMatrix.from_Matrix(a).convert_to(GF(3))
piv=modmatrix(M.T).rref()[1];N=M[list(piv),:]
null=Matrix(modmatrix(N).nullspace().to_Matrix().tolist()); assert null.shape==(4,12)
H=hermite_normal_form((3*Matrix.eye(11)).row_join(null[:,:11].T))
assert H.shape==(11,11) and H.det()==3**7
def tors(q):
    return next(i for i in (0,1,-1) if all(t%3==0 for t in M*Matrix([*q,i])))
def run():
    print('prime basis',ps,'pivot primes',[ps[i] for i in piv])
    print('point cubic classes rows',M.T.tolist())
    print('rank of descent on eleven generators plus order-three torsion',len(piv))
    print('mod-three kernel generators',null.tolist())
    print('projected kernel lattice determinant',H.det(),'kernel modulo 3 times the published free subgroup',3**4)
    # Free-coordinate LLL is solely for a short, verified kernel presentation.
    short=H.T.lll();K=[[*q,tors(q)] for q in short.tolist()]
    assert abs(short.det())==3**7
    print('integral kernel free basis, last coordinate denotes torsion',K)
    print('size of descent image',3**8,'S3 orbits',(3**7+1)//2)
    primes=[int(p) for p in primerange(1000000,1005000) if p%3==1][:40]
    with (here/'rank11_sieve.in').open('w') as out:
        print(11,8,len(primes),file=out)
        for q in N.T.tolist():print(*q,file=out)
        for p in primes:
            f=lambda v:v.numerator*pow(v.denominator,-1,p)%p
            print(p,*[f(a) for P in G+[T] for a in P],file=out)
if __name__=='__main__':run()

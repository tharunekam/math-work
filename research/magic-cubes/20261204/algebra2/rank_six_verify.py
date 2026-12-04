"""Independent rank-six seed, global cube-class map and modular saturation check."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from math import isqrt
import sys
from sympy import factorint,integer_nthroot,primerange,isprime,Matrix
from index_sixteen_verify import O,jmul,jadd,red,qadd

root=Path(__file__).resolve().parent.parent
saved=root/'highrank'

def cubeclass(q):
    a=Counter(factorint(abs(q.numerator)));a.subtract(factorint(q.denominator))
    return {p:int(e%3) for p,e in a.items() if e%3}

def root3(q):
    a,ok=integer_nthroot(abs(q.numerator),3);b,ok2=integer_nthroot(q.denominator,3)
    assert ok and ok2
    return F(a if q>=0 else -a,b)

def read_points():
    P,Q1,Q2,Pcopy,L,M,A,B,C,T=[tuple(map(F,z.split())) for z in (saved/'seed_3367_fullpoints.txt').read_text().splitlines()]
    assert Pcopy==P
    v=F(33**3-9**3,33**3-2**3);D=v*(1-v)
    assert v==F(35208,35929) and D==F(25384968,1290893041)
    assert {hi**3-lo**3 for lo,hi in ((2,15),(9,16),(33,34))}=={3367}
    for S,(r,s) in zip((P,Q1,Q2),[(1,1),(F(2,9),F(33,9)),(F(15,16),F(34,16))]):
        x,y=S
        b=(y+4*D)/(8*D)
        assert b==v*r**3 and 1-b==(1-v)*s**3 and x==-4*D*r*s
    assert qadd(P,L)==Q1 and qadd(P,M)==Q2
    group=[P,L,M,A,B,C]
    assert T==(0,4*D) and qadd(qadd(T,T),T) is None
    c=F(6,35929);d=4222483867;assert D==c**3*d
    row=(saved/'seed_3367_six_sat.in').read_text().split()
    assert row[:7]==['rank6','0','0','1','0',str((d*d-1)//4),'6']
    for i,S in enumerate(group):
        X,Y,Z=map(int,row[7+3*i:10+3*i])
        um,wm=F(X,Z),F(Y,Z)
        assert wm**2+wm==um**3+(d*d-1)//4
        assert S==(4*c*c*um,8*c**3*(wm+F(1,2)))
    for X,Y in group+[T]:assert Y**2==X**3+16*D**2
    classes=[cubeclass(Y+4*D) for X,Y in group+[T]]
    support=sorted(set().union(*classes))
    vectors=[[C.get(p,0) for p in support] for C in classes]
    admissible=[]
    for coeffs in product(range(3),repeat=7):
        if all(sum(i*V[j] for i,V in zip(coeffs,vectors))%3==0 for j in range(len(support))):
            admissible.append(coeffs)
    assert len(admissible)==81 and all(t[-1]==0 for t in admissible)
    kernel=[[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,0,1,1,0],[0,0,0,1,0,1],[3,0,0,0,0,0],[0,0,0,3,0,0]]
    assert abs(Matrix(kernel).det())==9
    for row in kernel:assert tuple(a%3 for a in row)+(0,) in admissible
    logged=[tuple(map(F,s.split())) for s in (saved/'seed_3367_kernel.txt').read_text().splitlines()[4:]]
    for co,exp in zip(kernel,logged):
        Q=None
        for i,S in zip(co,group):
            for _ in range(i):Q=qadd(Q,S)
        assert Q==exp
    b=lambda S:(S[1]+4*D)/(8*D)
    assert root3((b(Q2)-b(P))/(b(Q1)-b(P)))==F(9,16)
    # Determinant modulo 3 of evaluation at 7,19,31 proves independent descent directions.
    assert Matrix([[K.get(p,0) for p in (7,19,31)] for K in (classes[0],classes[3],classes[6])]).det()%3
    print('Rational normalization, original positive core, all six integral input points, original two columns, torsion and six kernel generators verified. Cube-class matrix support',support,'rows',vectors)
    print('Complete E/3E residue census: 2187 = 3^7 candidates, 81 in kernel; free index 9, full index 27, no nonzero pure or mixed torsion coefficient in the chosen kernel basis.')
    return D,group,T,classes

def affine(Q,p):
    X,Y,Z=Q
    if Z==0:return None
    inv=pow(Z,-1,p)
    return X*inv*inv%p,Y*inv**3%p

def small_log_matrix(pts,ell,p):
    pivot=next((u for u in pts if u[2]),None)
    if pivot is None:return None
    t=isqrt(ell)+1
    baby={};z=O
    for j in range(t):
        baby[affine(z,p)]=j
        z=jadd(z,pivot,p)
    neg=(z[0],-z[1]%p,z[2]);row=[]
    for U in pts:
        Y=U
        for i in range(t+1):
            j=baby.get(affine(Y,p))
            if j is not None:break
            Y=jadd(Y,neg,p)
        else:raise AssertionError('not in projected cyclic subgroup')
        n=(i*t+j)%ell
        assert affine(jmul(n,pivot,p),p)==affine(U,p)
        row.append(n)
    return row

def augment(echelon,row,ell):
    r=list(row)
    for j in sorted(echelon):
        a=r[j];r=[(u-a*v)%ell for u,v in zip(r,echelon[j])]
    if not any(r):return False
    h=next(j for j,n in enumerate(r) if n)
    inv=pow(r[h],-1,ell);echelon[h]=[n*inv%ell for n in r]
    return True

def modular(D,group,T,classes,filename):
    rows=[]
    for ell in primerange(2,2078):
        r=len(group)+(ell==3)
        echelon={};witness=[]
        if ell==3:
            for q in (7,19,31):
                assert augment(echelon,[c.get(q,0) for c in classes],3)
        for j in range(1,3001):
            p=ell*j-1
            if p<5 or p%3!=2 or not isprime(p):continue
            try:
                if not red(D,p):continue
                points=[(red(x,p),red(y,p),1) for x,y in (group+[T] if ell==3 else group)]
            except ValueError:continue
            projections=[jmul(j,S,p) for S in points]
            direction=small_log_matrix(projections,ell,p)
            if direction and augment(echelon,direction,ell):
                witness.append(str(p)+':'+','.join(map(str,direction)))
            if len(echelon)==r:break
        assert len(echelon)==r,(ell,list(echelon),witness)
        rows.append(str(ell)+' '+' '.join(witness))
    filename.write_text('ell prime:projected_direction ... ; ell=3 additionally uses descent valuations 7,19,31\n'+'\n'.join(rows)+'\n')
    print('Independently verified saturation at all',len(rows),'primes through 2077 using good-prime reductions. For ell=3 also use three exact cube-class valuations. First and last certificates:',rows[0],rows[-1])

if __name__=='__main__':
    D,group,T,classes=read_points()
    modular(D,group,T,classes,Path(__file__).with_name('rank_six_saturation.tsv'))

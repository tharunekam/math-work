"""Necessary trace residues for a degree-two multisection of the moving full-column curve."""
from itertools import product
from pathlib import Path
import sys
from sympy import primerange
import numpy as np

root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'algebra4'))
from function_field_verify import seed,affine,mul,jadd,O

class Quad:
    def __init__(self,p):
        self.p=p
        self.eta=next(n for n in range(2,p) if pow(n,(p-1)//2,p)==p-1)
        self.q=p*p; self.e=np.arange(self.q,dtype=np.int64)
        self.sqr=self.times(self.e,self.e)
        self.cube=self.times(self.e,self.sqr)
        self.inv=np.empty(self.q,dtype=np.int64);self.inv[0]=0
        for a in self.e[1:]:
            r,i=divmod(int(a),p)[::-1]
            h=pow((r*r-self.eta*i*i)%p,-1,p)
            self.inv[a]=r*h%p+p*((-i*h)%p)
        self.rs=[[] for _ in self.e]
        for x,c in enumerate(self.cube):self.rs[c].append(x)
        self.roots=np.array([[-1,-1,-1] if not row else (row+[-1,-1])[:3] for row in self.rs],dtype=np.int64)
        self.cube_set=self.roots[:,0]>=0
    def times(self,x,y):
        p=self.p;a,b=x%p,x//p;c,d=y%p,y//p
        return (a*c+self.eta*b*d)%p+p*((a*d+b*c)%p)
    def plus(self,x,y):
        p=self.p;return (x%p+y%p)%p+p*((x//p+y//p)%p)
    def scale(self,x,v):
        p=self.p;return x%p*v%p+p*(x//p*v%p)

def axis(p,u):
    a,b=1,u
    axial=[]
    for i in range(5):
        if i%2==0:axial.append(a)
        if i==4:break
        a3,b3=pow(a,3,p),pow(b,3,p)
        q=pow((a3+b3)%p,-1,p)
        a,b=b*(2*a3-b3)*q%p,a*(2*b3-a3)*q%p
    return (axial[1]**3-1)%p,(axial[2]**3-1)%p

def add(P,Q,p):
    if P is None:return Q
    if Q is None:return P
    x,y=P;z,w=Q
    if x==z:
        if (y+w)%p==0:return None
        slope=3*x*x*pow(2*y,-1,p)%p
    else:slope=(w-y)*pow(z-x,-1,p)%p
    u=(slope*slope-x-z)%p
    return u,(slope*(x-u)-y)%p

def valid_traces(field,A,B,P,D):
    p=field.p
    v=(P[1]*pow(4*D,-1,p)+1)*pow(2,-1,p)%p
    U=field.e[1:]
    ac=field.plus(field.cube[U],A);bc=field.plus(field.cube[U],B)
    good=field.cube_set[ac]&field.cube_set[bc]
    U=U[good];Aroot=field.roots[ac[good]];Broot=field.roots[bc[good]]
    i2=field.inv[field.sqr[U]]
    y=field.scale(field.plus(field.scale(field.times(field.cube[Aroot[:,0]],field.inv[field.cube[U]]),2*v),p-1),4*D)
    Xs=[];Ys=[];Rats=[]
    for j,k in product(range(3),repeat=2):
        J=Aroot[:,j];K=Broot[:,k];mask=(J>=0)&(K>=0)
        x=field.scale(field.times(field.times(J[mask],K[mask]),i2[mask]),-4*D)
        Xs.append(x);Ys.append(y[mask]);Rats.append((U[mask]<p)&(J[mask]<p)&(K[mask]<p))
    # w=0, with first root scaled to 1 and J,K in the third roots of unity.
    J,K=map(np.array,zip(*product(field.rs[1],repeat=2)))
    Xs.append(field.scale(field.times(J,K),-4*D));Ys.append(np.full(9,P[1]));Rats.append((J<p)&(K<p))
    X=np.concatenate(Xs);Y=np.concatenate(Ys);rat=np.concatenate(Rats)
    assert not np.any(field.sqr[Y]!=field.plus(field.cube[X],16*D*D%p))
    rational=set(zip(map(int,X[rat]),map(int,Y[rat])))
    traces=set()
    # Finite w=1,h=0 maps to O. Include only if J³=A, K³=B both lift over the given field.
    if any(x<p for x in field.rs[A]) and any(x<p for x in field.rs[B]):rational.add(None)
    if field.rs[A] and field.rs[B]:traces.add(None)
    for P0,P1 in product(rational,repeat=2):traces.add(add(P0,P1,p))
    xr,xi=X%p,X//p;yr,yi=Y%p,Y//p
    i=(xi!=0)
    slope=yi[i]*field.inv[xi[i]]%p
    tx=(slope*slope-2*xr[i])%p;ty=(slope*(xr[i]-tx)-yr[i])%p
    traces.update(zip(map(int,tx),map(int,ty)))
    for x,y in set(zip(map(int,X[~i]),map(int,Y[~i]))):
        if y<p:traces.add(add((x,y),(x,y),p))
        else:traces.add(None)
    return traces

def main(bound):
    t0=[v for v in product(range(-7,8),repeat=3) if sum(v)%3==2 and 765*sum(x*x for x in v)-45*sum(v)**2<=33096]
    controls={tuple(z.count(i) for i in range(3)) for z in product(range(3),repeat=2)}
    V=set(t0)
    print('bound 33096, candidate traces',len(V),'six known sums',sorted(controls),flush=True)
    for p0 in primerange(7,bound+1):
        p=int(p0)
        if p%3!=1:continue
        field=Quad(p);n=0;cuts=[]
        for u in range(1,p):
            data=seed(p,u)
            if not data:continue
            S,D=data
            A,B=axis(p,u)
            if A*B*(A-B)%p==0:continue
            n+=1
            possible=valid_traces(field,A,B,S[0],D)
            imgs=[[affine(mul(x,i,p),p) for i in range(-7,8)] for x in S]
            survivors={z for z in V if add(imgs[0][z[0]+7],add(imgs[1][z[1]+7],imgs[2][z[2]+7],p),p) in possible}
            if V!=survivors:cuts.append((u,len(V)-len(survivors),len(possible)))
            assert controls<=survivors
            V=survivors
        print('p',p,'good residues',n,'effective (u,excluded,allowed-traces)',cuts,'survivors',len(V),flush=True)
        if V==controls:break
    print('final',len(V),'remaining traces',sorted(V),flush=True)

if __name__=='__main__':main(int(sys.argv[1]))

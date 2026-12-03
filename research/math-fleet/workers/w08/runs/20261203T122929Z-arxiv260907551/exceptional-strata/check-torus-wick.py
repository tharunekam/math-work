import itertools
import numpy as np
from numpy.polynomial.hermite_e import hermegauss

I=np.eye(6)
F1,F2=I[:2]
zp=I[2]-1j*I[3]
zm=zp.conj()
wp=I[4]-1j*I[5]
wm=wp.conj()
def trip(a,b,c):
 return sum(np.einsum('i,j,k->ijk',*p) for p in itertools.permutations([a,b,c]))/6
C=(3+2j)*trip(F1,F1,zp)-5*trip(F2,F2,zp)+(2-3j)*trip(F1,F2,zp)+trip(zp,zp,zm)+(5-1j)*trip(zp,wp,wm)
lam=np.array([1.,2.,0,0,0,0])
B=np.array([2.,-1.,0,0,0,0])
J=np.zeros((6,6)); J[3,2]=1;J[2,3]=-1
J2=np.zeros((6,6));J2[5,4]=1;J2[4,5]=-1
m,w=hermegauss(4)
samples=np.array(list(itertools.product(range(4),repeat=6)))
h=m[samples]
weights=w[samples].prod(axis=1)/(2*np.pi)**3
k=np.einsum('ijk,nj,nk->ni',C,h,h)
s=h@lam
t=(s[:,None]*(h@J.T))+(h@B)[:,None]*(h@J2.T)
d=np.einsum('ijk,nj,nk->ni',C.conj(),h,k)
Z=6*s[:,None]*(d-d.conj())+5*((k.conj()@lam)[:,None]*k-(k@lam)[:,None]*k.conj())
lhs=np.einsum('n,ni,ni->',weights,Z,t)/1j
U=np.einsum('ijk,i->jk',C,lam)
q=U@lam
tr=np.einsum('ijj->i',C)
rhs=8*np.dot(lam,lam)*np.vdot(C,C).real+4*np.vdot(U,U).real-20*np.vdot(tr,q).real
print('quadrature',lhs,'closed form',rhs)
assert np.allclose(lhs,rhs)

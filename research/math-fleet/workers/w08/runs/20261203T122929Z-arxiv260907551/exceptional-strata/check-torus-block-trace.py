import itertools
import numpy as np
from numpy.polynomial.hermite_e import hermegauss
I=np.eye(8)
F1,F2=I[:2]
def trip(a,b,c):
 return sum(np.einsum('i,j,k->ijk',*p) for p in itertools.permutations([a,b,c]))/6
def pp(i): return I[i]-1j*I[i+1]
z,w,v=pp(2),pp(4),pp(6)
lam=np.array([1.,2.])
# standard weights are λ, 4λ, −3λ.  Their independent fictitious rotation
# rates $b_j$ are not proportional to their genuine weights.
C=((3+2j)*trip(F1,F1,z)-5*trip(F2,F2,z)+(2-3j)*trip(F1,F2,z)
  +(4+1j)*trip(F1,w,v)+(3-5j)*trip(F2,w,v)
  +(2-7j)*trip(z,z,z.conj())+(5-1j)*trip(z,w,w.conj()))
def linear_coefficient(h0,zvec):
 p=np.einsum('ijk,j,k->i',C,h0,h0)
 g=np.einsum('ijk,j,k->i',C,h0,zvec)
 D0=np.einsum('ijk,j,k->i',C.conj(),zvec,p)+2*np.einsum('ijk,j,k->i',C.conj(),h0,g)
 s=h0[:2]@lam
 lf=np.r_[lam,np.zeros(6)]
 return (6*s*(D0-D0.conj())+10*(np.vdot(g,lf)*p-(g@lf)*p.conj()))/1j
rates=[3.,-1.,4.]
J=np.zeros((8,8))
for idx,val in zip([2,4,6],rates):
 J[idx+1,idx]=val;J[idx,idx+1]=-val
h=np.array([2.,-3.,0,0,0,0,0,0])
lhs=sum(np.dot(linear_coefficient(h,j),J@j) for j in I[2:])
p=np.einsum('ijk,j,k->i',C,h,h)
Q=np.einsum('ijk,j->ik',C,h)[:,:2]
S=np.einsum('ijk,j->ik',C,h)[2:,2:]
s=h[:2]@lam
rhs=24*s*rates[0]*np.vdot(Q,Q).real-20*rates[0]*np.vdot(Q@lam,p).real+12*s*(rates[1]+rates[2])*np.vdot(S,S).real
print('arbitrary skew block test',lhs,rhs)
assert np.allclose(lhs,rhs)

from scipy.optimize import minimize_scalar
from math import *
def H(x):
 if not 0<x<1:return 0.
 return -x*log(x)-(1-x)*log(1-x)
def rates(theta,p):
 def original(x):return log(exp(x)+exp(-2*theta)-1+x*(exp(-theta)-1))-2*log(x)
 u=minimize_scalar(original,bounds=(.05,8),method='bounded')
 A=u.fun+2*log(2)-2
 a=theta+log1p(p*(cosh(theta)-1))
 def rate(k,j):
  return H(k)-log(2)+k*H(j/k)+(1-k)*H((2*k-j)/(1-k))-H(2*k)-2*theta*k+a*j
 def inner(k):
  lo=max(0,3*k-1);hi=k
  v=minimize_scalar(lambda j:-rate(k,j),bounds=(lo,hi),method='bounded',options={'xatol':1e-12})
  return max(-v.fun,rate(k,lo),rate(k,hi))
 v=minimize_scalar(lambda k:-inner(k),bounds=(.0000001,.49999999),method='bounded')
 return A,max(-v.fun,-log(2), -.5*theta+.5*log1p(p*(cosh(theta)-1)))
for theta in [-1,-.6,-.25,.25,.5,.7,.9,1,1.1,1.3,1.5,2,3]:
 print(theta,*[round(rates(theta,p)[0]-rates(theta,p)[1],6) for p in [0,1/8,1/4,3/8]])

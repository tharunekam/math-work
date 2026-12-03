from math import *
from scipy.optimize import minimize_scalar,brentq
def H(x):
 return -x*log(x)-(1-x)*log(1-x) if 0<x<1 else 0
def B(t):
 def u(x):return H(x)-log(2)-2*t*x+x*log1p(2*x*expm1(t))
 z=minimize_scalar(lambda x:-u(x),bounds=(0,.5),method='bounded')
 return z.x,-z.fun
def A(t):
 def pal(x):return exp(x)+exp(-2*t)-1 + x*(exp(-t)-1)
 res=minimize_scalar(lambda x:log(pal(x))-2*log(x),bounds=(.3,4),method='bounded')
 return res.x,2*log(2)-2+res.fun
for t in [.1,.2,.3,.4,.5,.6,.7,.8,.9,1,1.2,1.5,2,3]:
 aa=A(t);bb=B(t)
 print(t,aa,bb,aa[1]-bb[1])

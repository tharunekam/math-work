from fractions import Fraction as F
from math import isqrt
import sympy as s,json
m,p,v,c=s.symbols("m p v c");mu=m*p
same=(mu*(mu-1)*(mu-2)+3*(mu-1)*v)/(m*(m-1)*(m-2))-p**3-3*p*(v-m*p*(1-p))/(m*(m-1))
same_target=(1-2*p)*(2*mu*(1-p)-3*v)/(m*(m-1)*(m-2))
mixed=(mu**2*(mu-1)+mu*v+(2*mu-1)*c)/(m*m*(m-1))-p**3-p*((v-m*p*(1-p))/(m*(m-1))+2*c/(m*m))
mixed_target=-(1-2*p)*c/(m*m*(m-1))
assert s.cancel(same-same_target)==0
assert s.cancel(mixed-mixed_target)==0
out=[]
K=2**20
for t in [64,68,128,1024,2**44]:
 r=K*t;B=t*r*(2*r-1)//2;n=t*B;N=n//2;p0=F(r,B);mu0=F(r,2);a=p0*(1-p0)/(B-1)
 sig=F(r,8)*(1-p0);nu=(B*B*p0*(1-p0)-sig)/(4*(B-1))
 gamdiag=sig/4+nu;gamoffsum=3*nu-sig/4
 assert gamdiag<=F(9,16)*mu0 and gamoffsum<=2*mu0
 az=2*isqrt(sig.numerator//(4*sig.denominator))+2;ay=isqrt(nu.numerator//nu.denominator)+1
 assert F(az,2)+ay+1<=F(r,8)
 beta_s=4*nu/((t-1)*B*B)
 assert n*beta_s<=F(9,8)*p0 and 2*beta_s<=p0*p0/4
 assert F(64,K)<=F(1,4) and n*p0*p0<2
 assert p0<=F(1,128) and N>=2**21
 assert F(3240,N-183)<=F(1,512)
 out.append(dict(t=t,r=r,N=str(N),site_gap_at_least_p_times=str((1-p0)/8),all_exact_size_and_cumulant_bounds="passed"))
ratio=F(172800,2**22)+F(664352,2**44)
assert ratio<F(1,16)
print(json.dumps(dict(scope="Symbolic cumulant identities and exact parameter checks for the cubic-Schur/full-quartic reduction. The remaining genuine-baseline collision inequality is not verified here.",same_population_cumulant="symbolic residual0",two_population_cumulant="symbolic residual0",parameters=out,schur_plus_overlap_relative_bound_at_t_2pow44=str(ratio),comparison="less than1/16; quartic repair term kept separate"),indent=2))

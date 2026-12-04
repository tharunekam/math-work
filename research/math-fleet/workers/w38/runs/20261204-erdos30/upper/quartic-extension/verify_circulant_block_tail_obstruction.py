from fractions import Fraction as F
from math import isqrt
import json
geometries=[]
for t,m,L in [(8,32,2),(16,64,4),(64,128,8)]:
 assert 8*L<=m
 g={h:1 if h<2*L or h>=3*L else -2 for h in range(L,4*L)}
 assert sum(g.values())==0 and sum(h*v for h,v in g.items())==0
 cum=[sum(v for h,v in g.items() if h<=i) for i in range(4*L)]
 assert sum(v*v for v in cum)==L**3+L
 W={(i,j):g.get(j-i,0) for i in range(m) for j in range(i+1,m)}
 X=[[g.get(m+j-i,0) for j in range(m)] for i in range(m)]
 deg=[sum(v for e,v in W.items() if i in e) for i in range(m)]
 row=[sum(v) for v in X];col=[sum(X[i][j] for i in range(m)) for j in range(m)]
 assert sum(W.values())==0 and sum(row)==0
 assert all(deg[i]+row[i]+col[i]==0 for i in range(m))
 assert sum(x*x for x in deg)==2*(L**3+L)
 assert sum(x*x for x in row)==sum(x*x for x in col)==L**3+L
 n=2*t*m
 E=2*t*(sum(v*v for v in W.values())+sum(x*x for rr in X for x in rr))
 M=2*t*(F(sum(x*x for x in deg),m-2)+F(sum(x*x for x in row)+sum(x*x for x in col),m))
 assert E==6*n*L
 assert M==4*t*(L**3+L)*(F(1,m-2)+F(1,m))
 D=sum(((n-2*h)**2+(2*h)**2)*v*v for h,v in g.items())
 assert D>=(n-10*L)*E
 geometries.append(dict(t=t,m=m,L=L,n=n,pair_norm2=E,count_projection="zero on every block type",mixed_norm2=str(M),mixed_fraction=str(M/E),difference_energy=D,all_exact_geometry="passed"))
K=t=2**20;sqrt_t=isqrt(t);r=K*t;B=t*r*(2*r-1)//2;m=B//2;n=t*B;p=F(r,B)
assert m%(4*sqrt_t)==0
L=m//(4*sqrt_t);mu=F(r,2);sig=F(r,8)*(1-p);nu=(B*B*p*(1-p)-sig)/(4*(B-1));v=sig/4+nu
theta=F(m*m*(m-2),2*(m-1)**2)/p*((1-2*p)**2/(m-2)**2+v*(F(1,(m-2)**2)+F(1,m*m)+F(2,(t-1)*m*(m-2))))
assert theta<F(3,4)
mixed_fraction=F(2*(L*L+1)*(m-1),3*m*m*(m-2))
assert mixed_fraction>=F(1,24*t)
repair=(86400*sqrt_t+332176)*p*t+884736*p*p*t
upper=F(3*t,m)+F(40*t,n)+F(2800,K)+F(5,4*sqrt_t)-F(1,96)+repair
assert upper<-F(1,160)
assert F(256,225)+1+F(32,945)<=F(9,4)
assert F(1,16)+F(81,128)<F(3,4)
result=dict(scope="Exact rational verification of the circulant obstruction geometry and parameter inequality. This is a no-go for the specified block-count baseline with its bounded repair, not a result about the Erdos30 root.",finite_geometries=geometries,large_parameter_witness=dict(K=K,t=t,r=str(r),m=str(m),n=str(n),L=str(L),mixed_variance_coefficient="theta<3/4 exactly",mixed_fraction_lower_bound="1/(24t)",scaled_repair_upper=str(repair),scaled_final_upper=str(upper),certified_final_inequality="S_final(f)<-p^2||f||^2/(160t)"),general_scalar_checks="all passed")
print(json.dumps(result,indent=2))

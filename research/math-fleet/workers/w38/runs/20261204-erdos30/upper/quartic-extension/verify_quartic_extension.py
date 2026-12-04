from fractions import Fraction as F
from itertools import combinations
from math import comb
import json
def r2(d,N):
 D=sum(d);return{(a,b):(d[a]+d[b])/(N-2)-D/((N-1)*(N-2)) for a,b in combinations(range(N),2)}
def r3(b,N):
 ss=[sum(v for e,v in b.items() if a in e) for a in range(N)];S=sum(b.values())
 return{T:sum(b[e] for e in combinations(T,2))/(N-4)-sum(ss[a] for a in T)/((N-4)*(N-3))+2*S/((N-4)*(N-3)*(N-2)) for T in combinations(range(N),3)}
def r4(b,N):
 edges=list(combinations(range(N),2))
 ss={e:sum(v for T,v in b.items() if set(e)<=set(T)) for e in edges}
 tt=[sum(v for T,v in b.items() if a in T) for a in range(N)];S=sum(b.values())
 return{Q:sum(b[T] for T in combinations(Q,3))/(N-6)-sum(ss[e] for e in combinations(Q,2))/((N-6)*(N-5))+2*sum(tt[a] for a in Q)/((N-6)*(N-5)*(N-4))-6*S/((N-6)*(N-5)*(N-4)*(N-3)) for Q in combinations(range(N),4)}
pure=[];aaab=[];aabb=[]
for N in [7,8,10]:
 b={T:F(sum((j+2)*x for j,x in enumerate(T))%19-9,11) for T in combinations(range(N),3)}
 u=r4(b,N)
 assert all(sum(v for Q,v in u.items() if set(T)<=set(Q))==w for T,w in b.items())
 pure.append(dict(N=N,triples=len(b),four_sets=len(u),right_inverse="passed"))
for N in [5,6,8]:
 es=list(combinations(range(N),2));ts=list(combinations(range(N),3))
 u={(T,z):F((sum((j+2)*x for j,x in enumerate(T))+7*z)%23-11,17) for T in ts for z in range(N)}
 beta={T:sum(u[T,z] for z in range(N)) for T in ts}
 gamma={(e,z):sum(u[T,z] for T in ts if set(e)<=set(T)) for e in es for z in range(N)}
 lb={e:sum(beta[T] for T in ts if set(e)<=set(T)) for e in es}
 corr={z:r3({e:gamma[e,z]-lb[e]/N for e in es},N) for z in range(N)}
 v={(T,z):beta[T]/N+corr[z][T] for T in ts for z in range(N)}
 assert all(sum(v[T,z] for z in range(N))==beta[T] for T in ts)
 assert all(sum(v[T,z] for T in ts if set(e)<=set(T))==gamma[e,z] for e in es for z in range(N))
 aaab.append(dict(N=N,four_sets=len(u),both_margin_types="passed"))
for N in [4,5,6]:
 es=list(combinations(range(N),2))
 u={(e,f):F((7*e[0]+3*e[1]+11*f[0]+5*f[1])%29-14,19) for e in es for f in es}
 P={(e,z):sum(u[e,f] for f in es if z in f) for e in es for z in range(N)}
 Q={(a,f):sum(u[e,f] for e in es if a in e) for a in range(N) for f in es}
 T={(a,z):sum(P[e,z] for e in es if a in e) for a in range(N) for z in range(N)}
 assert all(T[a,z]==sum(Q[a,f] for f in es if z in f) for a in range(N) for z in range(N))
 aq={f:r2([Q[a,f] for a in range(N)],N) for f in es}
 pb={e:r2([P[e,z] for z in range(N)],N) for e in es}
 at={z:r2([T[a,z] for a in range(N)],N) for z in range(N)}
 atb={e:r2([at[z][e] for z in range(N)],N) for e in es}
 v={(e,f):aq[f][e]+pb[e][f]-atb[e][f] for e in es for f in es}
 assert all(sum(v[e,f] for f in es if z in f)==P[e,z] for e in es for z in range(N))
 assert all(sum(v[e,f] for e in es if a in e)==Q[a,f] for a in range(N) for f in es)
 aabb.append(dict(N=N,four_sets=len(u),both_margin_types="passed"))
norms=[]
for N in [12,20,40,100,1920]:
 d4=(N-6)*(N-5)*(N-4)*(N-3)
 c4=lambda j:F(int(j==3),N-6)-F(comb(j,2),(N-6)*(N-5))+F(2*j,(N-6)*(N-5)*(N-4))-F(6,d4)
 z4=sum(comb(4,j)*comb(N-4,3-j)*abs(c4(j)) for j in range(4))
 c3=lambda j:F(int(j==2),N-4)-F(j,(N-4)*(N-3))+F(2,(N-4)*(N-3)*(N-2))
 z3=sum(comb(3,j)*comb(N-3,2-j)*abs(c3(j)) for j in range(3))
 z2=2*abs(F(1,N-2)-F(1,(N-1)*(N-2)))+(N-2)*F(1,(N-1)*(N-2))
 assert z4<=F(80,N) and z3<=F(32,N) and z2<=F(8,N)
 norms.append(dict(N=N,R4_row_l1=str(z4),R3_row_l1=str(z3),R2_row_l1=str(z2)))
forbidden=[]
for n in [8,12,20,32]:
 mx=0;cnt=0
 for T in combinations(range(n),3):
  if T[0]+T[2]==2*T[1]:continue
  bad=0
  for x in range(n):
   if x in T:continue
   a,b,c,d=sorted(T+(x,))
   ap=any(u+w==2*v for u,v,w in combinations((a,b,c,d),3))
   if ap or a+d==b+c:bad+=1
  mx=max(mx,bad);cnt+=1
 assert mx<=12
 forbidden.append(dict(n=n,non_AP_triples=cnt,max_forbidden_cofaces=mx))
projectors=[]
for m in [5,6,8,10]:
 r=m//2
 law0=[(r-1,F(1,2)),(r+1,F(1,2))]
 law1=[(r-2,F(1,8)),(r,F(3,4)),(r+2,F(1,8))]
 moment=lambda law,k:sum(w*x**k for x,w in law)
 assert all(moment(law0,k)==moment(law1,k) for k in range(4))
 delta=moment(law1,4)-moment(law0,4)
 es=list(combinations(range(m),2));E=len(es);fall=m*(m-1)*(m-2)*(m-3)
 co=[delta/F(2*m*(m-1)), -delta/F(m*(m-1)*(m-2)), delta/F(fall)]
 for e in es:
  for f in es:
   P0=F(1,E);P1=(F(len(set(e)&set(f)))-F(4,m))/(m-2);P2=int(e==f)-P0-P1
   actual=delta/F(fall) if not(set(e)&set(f)) else F(0)
   assert actual==co[0]*P0+co[1]*P1+co[2]*P2
 assert co[0]+(m-1)*co[1]+(E-m)*co[2]==0
 projectors.append(dict(m=m,pair_dimension=E,delta_fourth=str(delta),coefficients=[str(c) for c in co],all_matrix_entries="passed",trace_change=0))
result=dict(scope="Exact finite arithmetic checks of the color-refined quartic inverses, forbidden-coface count, and three fourth-moment projector coefficients. No full pair-PSD conclusion.",pure_R4=pure,AAAB=aaab,AABB=aabb,inverse_row_norms=norms,forbidden_cofaces=forbidden,fourth_moment_projectors=projectors)
print(json.dumps(result,indent=2))

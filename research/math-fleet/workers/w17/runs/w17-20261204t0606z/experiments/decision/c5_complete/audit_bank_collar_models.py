import json,sys,math
from fractions import Fraction as F
N=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
V=range(16);ALL=65535
def nb(s):
 r=0
 for i in V:
  if s>>i&1:r|=N[i]
 return r
inds=[s for s in range(1,65536) if not(s&nb(s))]
maxinds=[s for s in inds if all(s>>i&1 or s&N[i] for i in V)]
for row in json.loads(sys.argv[1]):
 w=list(map(F,row['w']));D=math.lcm(*(x.denominator for x in w));a=[int(x*D) for x in w];assert sum(a)==D and min(a)>=0
 M=[0]*65536;E=[0]*65536;AD=[0]*65536
 for s in range(1,65536):
  z=s&-s;i=z.bit_length()-1;t=s^z;M[s]=M[t]+a[i];E[s]=E[t]+2*a[i]*M[N[i]&t]
 dg=[M[n] for n in N]
 for s in range(1,65536):
  z=s&-s;i=z.bit_length()-1;AD[s]=AD[s^z]+a[i]*dg[i]
 P=[E[ALL]-2*AD[s]+2*E[s] for s in range(65536)]
 INF=D*D*2;mn=[P[s] if 2*M[s]<=D else INF for s in range(65536)];who=list(range(65536))
 for i in V:
  bit=1<<i
  for s in range(65536):
   if s&bit and mn[s^bit]<mn[s]:mn[s]=mn[s^bit];who[s]=who[s^bit]
 best=(INF,0,0)
 for s in range(65536):
  if 2*M[s]<=D:best=min(best,(max(P[s],mn[ALL^s]),s,who[ALL^s]))
 bq,s,t=best
 assert not(s&t) and 2*M[s]<=D and 2*M[t]<=D and 25*bq<=2*D*D
 alpha=max(M[s] for s in inds)
 def pairs(bases):
  best=(F(2),0,0)
  for A in bases:
   if 2*M[A]>D:continue
   cross=[a[v]*M[N[v]&A] for v in V]
   for B in inds:
    if A&B or 2*(M[A]+M[B])<D or not M[B]:continue
    e=sum(cross[v] for v in V if B>>v&1)
    q=F((D-2*M[A])*e,D*D*M[B])
    best=min(best,(q,A,B))
  return [str(best[0]),best[1],best[2]]
 print(json.dumps({'alpha_bound':row['alpha'],'numerators':a,'denominator':D,'alpha':str(F(alpha,D)),'maximum_degree':str(F(max(dg),D)),'core_mass':str(F(M[255],D)),'light_shore_pair':[s,t],'shore_masses':[str(F(M[s],D)),str(F(M[t],D))],'ordered_pair_endpoint_energies':[str(F(P[s],D*D)),str(F(P[t],D*D))],'max_weight_independent_base_best':pairs([s for s in inds if M[s]==alpha]),'inclusion_maximal_base_best':pairs(maxinds),'scope':'Real rational weight satisfies the linear relaxation but fails the proved general cheap-light-shore exclusion; not a residual target counterexample.'}),flush=True)

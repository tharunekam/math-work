from fractions import Fraction as F
import json
N=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136];V=range(16)
a=[52,35,62,0,109,0,0,117,93,93,62,136,46,109,0,86];D=sum(a);w=[F(x,D) for x in a]
mass=lambda s:sum((w[i] for i in V if s>>i&1),F(0))
inds=[s for s in range(65536) if all(not(s&N[i]) for i in V if s>>i&1)]
best=(F(2),None); costs=[]
for u in V:
 for v in V:
  if not(N[u]>>v&1):continue
  A=N[u];B=65535^(N[u]|N[v]);p=(F(1,2)-mass(A))/mass(B);assert 0<=p<=1
  f=[w[i]*(1 if A>>i&1 else p if B>>i&1 else 0) for i in V]
  q=sum((f[i]*f[j] for i in V for j in V if N[i]>>j&1),F(0));assert q>F(1,25)
  best=min(best,(q,(u,v)));costs.append([u,v,str(q)])
M=[0]*65536;E=[0]*65536
for s in range(1,65536):
 z=s&-s;i=z.bit_length()-1;t=s^z;M[s]=M[t]+a[i];E[s]=E[t]+2*a[i]*M[N[i]&t]
bb=(10**18,None)
for s in range(65536):
 r=D//2-M[s]
 if r<0:continue
 for j in V:
  if s>>j&1 or r>a[j]:continue
  q=E[s]+2*r*M[s&N[j]];bb=min(bb,(q,(s,j)))
print(json.dumps(dict(numerators=a,denominator=D,alpha=str(max(map(mass,inds))),maximum_degree=str(max(map(mass,N))),core=str(mass(255)),minimum_edge_method=str(best[0]),attainer=best[1],all_82_fail=True,ordinary_mask=bb[1],ordinary_ordered_energy=str(F(bb[0],D*D)),costs=costs),indent=2))

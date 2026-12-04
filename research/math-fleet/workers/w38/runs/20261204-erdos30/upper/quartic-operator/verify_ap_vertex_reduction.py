from itertools import combinations
from math import gcd
import numpy as np,json
out=[]
for n in [8,12,20,32]:
 pairs=list(combinations(range(n),2));ix={e:i for i,e in enumerate(pairs)};m=len(pairs)
 V=np.zeros((n,m),dtype=np.int16);U=np.zeros((m,n),dtype=np.int16)
 B=np.zeros((3*n-4,m),dtype=np.int16)
 H=np.zeros((m,m),dtype=np.int16);Hc=H.copy()
 for j,(a,b) in enumerate(pairs):
  V[a,j]=V[b,j]=1;B[b-a-1,j]=1;B[n+a+b-2,j]=1
 for a,b,c in combinations(range(n),3):
  if a+c!=2*b:continue
  edges=[ix[(a,b)],ix[(a,c)],ix[(b,c)]]
  U[edges[0],c]=U[edges[1],b]=U[edges[2],a]=1
  for e,f in combinations(edges,2):H[e,f]=H[f,e]=1
  e,f=ix[(a,b)],ix[(b,c)];Hc[e,f]=Hc[f,e]=1
 M=np.zeros((m,m),dtype=np.int16);Aa=M.copy();Ap=M.copy();Em=M.copy();A4=M.copy();Af=M.copy()
 types=set();maxaps=0;quadcount=0
 for a,b,c,d in combinations(range(n),4):
  S=(a,b,c,d);h=sum(x+z==2*y for x,y,z in combinations(S,3));par=(a+d==b+c)
  maxaps=max(maxaps,h)
  if h>=2:
   g=gcd(gcd(b-a,c-a),d-a);typ=tuple((x-a)//g for x in S)
   assert typ in [(0,1,2,3),(0,1,2,4),(0,2,3,4)];types.add(typ)
  assert h<=2
  is4=(b-a==c-b==d-c)
  assert bool(h and par)==is4
  for e0,f0 in [((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))]:
   e,f=ix[e0],ix[f0]
   for A,value in [(M,h),(Aa,int(h>0)),(Ap,int(par)),(Em,max(h-1,0)),(A4,int(is4)),(Af,int(h>0 or par))]:
    A[e,f]=A[f,e]=value
  quadcount+=1
 assert np.array_equal(M,U@V+V.T@U.T-2*H)
 assert np.array_equal(Ap,B.T@B-2*np.eye(m,dtype=np.int16)-Hc)
 assert np.array_equal(Aa,M-Em)
 assert np.array_equal(Af,B.T@B+U@V+V.T@U.T-2*np.eye(m,dtype=np.int16)-Hc-2*H-Em-A4)
 deg=lambda A:int(max(A.sum(1)))
 assert deg(H)<=6 and deg(Hc)<=2 and deg(Em)<=18 and deg(A4)<=6
 out.append(dict(n=n,pair_count=m,four_sets=quadcount,max_APs_in_four_set=maxaps,multiple_AP_shapes=sorted(types),max_degrees=dict(H=deg(H),H_chain=deg(Hc),multiple_AP=deg(Em),AP4=deg(A4)),identities="all exact integer matrix identities passed"))
print(json.dumps(dict(scope="Exact verification of the analytic forbidden-four-set decomposition; not a proof of full moment PSD.",cases=out),indent=2))

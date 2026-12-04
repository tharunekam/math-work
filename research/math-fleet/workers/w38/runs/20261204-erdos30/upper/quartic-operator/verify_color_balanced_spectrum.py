import numpy as np,json
from scipy.linalg import eigh
out=[]
for n in [12,20,40,80,160,320]:
 N=n//2;l=3*n-4;BB=np.zeros((l,l));F0=np.zeros((l,N));F1=F0.copy();FA=F0.copy();FB=F0.copy()
 for a in range(n):
  for b in range(a+1,n):
   labels=[b-a-1,n+a+b-2]
   for x in labels:
    for y in labels:BB[x,y]+=1
    if a%2==b%2:
     F=F0 if a%2==0 else F1;F[x,a//2]+=1;F[x,b//2]+=1
    else:
     aa=a if a%2==0 else b;bb=b if a%2==0 else a
     FA[x,aa//2]+=1;FB[x,bb//2]+=1
 G=BB.copy()
 for F in [F0,F1]:
  row=F.sum(1);G-=F@F.T/(N-2);G+=np.outer(row,row)/(2*(N-1)*(N-2))
 row=FA.sum(1);G-=FA@FA.T/N+FB@FB.T/N;G+=np.outer(row,row)/(N*N)
 even=[d-1 for d in range(1,n) if d%2==0]+[n+s-2 for s in range(1,2*n-2) if s%2==0]
 odd=[d-1 for d in range(1,n) if d%2]+[n+s-2 for s in range(1,2*n-2) if s%2]
 assert np.max(np.abs(G[np.ix_(even,odd)]))<1e-9
 ve=eigh(G[np.ix_(even,even)],eigvals_only=True);vo=eigh(G[np.ix_(odd,odd)],eigvals_only=True)
 out.append(dict(n=n,top_even=float(ve[-1]),top_odd=float(vo[-1]),rank_even=int(sum(ve>1e-7)),rank_odd=int(sum(vo>1e-7)),residual_pair_dim=n*(n-1)//2-2*n+1))
print(json.dumps(out,indent=2))

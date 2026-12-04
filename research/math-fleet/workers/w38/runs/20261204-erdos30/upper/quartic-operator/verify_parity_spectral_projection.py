import numpy as np
from scipy.linalg import eigh
import json
out=[]
for n in [20,40,80,160,320]:
 l=3*n-4; G=np.zeros((l,l)); F=np.zeros((l,n)); counts=np.zeros(l)
 for a in range(n):
  for b in range(a+1,n):
   d=b-a-1; s=(n-1)+(a+b-1)
   counts[d]+=1;counts[s]+=1;G[d,s]+=1;G[s,d]+=1
   F[d,a]+=1;F[d,b]+=1;F[s,a]+=1;F[s,b]+=1
 G+=np.diag(counts);rows=F.sum(axis=1)
 G-=F@F.T/(n-2);G+=np.outer(rows,rows)/(2*(n-1)*(n-2))
 signs=np.array([(-1.)**d for d in range(1,n)]+[(-1.)**s for s in range(1,2*n-2)])
 Bq=counts*(signs+1/(n-1))
 normq2=n*(n-1)/2-n/(2*(n-1))
 vals,vec=eigh(G,subset_by_index=[l-1,l-1])
 overlap=float((vec[:,0]@Bq)**2/(vals[0]*normq2))
 G2=G-np.outer(Bq,Bq)/normq2
 v2=eigh(G2,subset_by_index=[l-4,l-1],eigvals_only=True)
 out.append({"n":n,"original_top":float(vals[0]),"top_eigenvector_parity_squared_overlap":overlap,"top4_after_exact_parity_projection":v2.tolist(),"pair_harmonic_dim":n*(n-1)//2-n,"after_parity_dim":n*(n-1)//2-n-1})
print(json.dumps(out,indent=2))

from pathlib import Path
import json,random,math
P=Path(__file__).resolve().parent
data=json.loads((P/'short_units.json').read_text())['units'];n=589
rows=[[dict(v['exponent_pairs']).get(i,0) for v in data] for i in range(n)]
def det(X):
 X=[r[:] for r in X];sgn=prev=1;m=len(X)
 for k in range(m-1):
  if X[k][k]==0:
   j=next((j for j in range(k+1,m) if X[j][k]),None)
   if j is None:return 0
   X[j],X[k]=X[k],X[j];sgn=-sgn
  x=X[k][k]
  for i in range(k+1,m):
   for j in range(k+1,m):
    v=x*X[i][j]-X[i][k]*X[k][j];assert v%prev==0;X[i][j]=v//prev
  prev=x
 return sgn*X[-1][-1]
free=json.loads((P/'discovery.json').read_text())['free_columns'];rng=random.Random(677);g=0;out=[]
for j in range(1000):
 skip=free if j==0 else sorted(rng.sample(range(n),19))
 d=abs(det([rows[i] for i in skip]));ng=math.gcd(g,d)
 if ng==g:continue
 out.append(dict(omit_columns_0_based=skip,predicted_absolute_determinant=d));g=ng
 if g==1:break
assert g==1
(P/'coprime_minors.json').write_text(json.dumps(out,indent=2)+'\n');print('minors',len(out))

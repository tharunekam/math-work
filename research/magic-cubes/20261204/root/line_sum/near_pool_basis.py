"""Lower bounds and independent directions after pooling eight-cube axes by their twist."""
from near_axis import *
from math import lcm
def mul(P,n,p):
 S=None
 while n:
  if n&1:S=add(S,P,p)
  P=add(P,P,p);n//=2
 return S
def pivots(rows,ell,n):
 A=[r.copy() for r in rows];piv=[]
 for j in range(n):
  k=len(piv);h=next((i for i in range(k,len(A)) if A[i][j]%ell),None)
  if h is None:continue
  A[k],A[h]=A[h],A[k];u=pow(A[k][j],-1,ell);A[k]=[x*u%ell for x in A[k]]
  for i in range(len(A)):
   if i!=k:
    w=A[i][j];A[i]=[(x-w*y)%ell for x,y in zip(A[i],A[k])]
  piv.append(j)
 return piv
source=json.loads((here/'near_pool.json').read_text())['groups']
groups={int(k):{(F(b),-F(a)) for a,b in g['pairs']} for k,g in source.items()}
for line in (here/'near_pool7500.tsv').read_text().splitlines():
 d,side,x,y,s=map(int,line.split());assert y**3+(-1 if side else 1)*x**3==d*s**3
 groups[d].add((F(y,s),F((-1 if side else 1)*x,s)))
out={}
for d,pairs in groups.items():
 src=source[str(d)];pairs=sorted(pairs,key=lambda t:(max(z.denominator for z in t),max(abs(z.numerator) for z in t),t))
 G=[(12*d/(u+v),36*d*(u-v)/(u+v)) for u,v in pairs];assert all(y*y==x**3-432*d*d for x,y in G)
 cert=(0,[],[],[])
 for ell in (5,7,11):
  rs=[];ps=[];pi=[]
  for p0 in primerange(5,7500):
   p=int(p0)
   if p%3!=2 or (p+1)%ell or d%p==0:continue
   im=[mul(reduce_pt(P,p),(p+1)//ell,p) for P in G];S=next((P for P in im if P is not None),None)
   if S is None:continue
   logs={mul(S,k,p):k for k in range(ell)};assert len(logs)==ell
   w=[logs[P] for P in im];pp=pivots(rs+[w],ell,len(G))
   if len(pp)>len(pi):rs.append(w);ps.append(p);pi=pp
   if len(pi)==min(len(G),src['upper']):break
  if len(pi)>len(cert[1]):cert=(ell,pi,ps,rs)
  if len(pi)==min(len(G),src['upper']):break
 ell,pi,ps,rs=cert;assert max(s[4] for s in src['seeds'])<=len(pi)<=src['upper']
 out[d]=dict(points=[[str(v) for v in P] for P in G],basis_indices=pi,ell=ell,primes=ps,rows=rs,lower=len(pi),upper=src['upper'],seeds=src['seeds'])
J=dict(groups=out,intervals={str(k):v for k,v in Counter((r['lower'],r['upper']) for r in out.values()).items()},higher_seed_axes=sum(r['lower']>s[4] for r in out.values() for s in r['seeds']))
(here/'near_pool_bases.json').write_text(json.dumps(J,separators=(',',':'))+'\n');print(J['intervals'],J['higher_seed_axes'])

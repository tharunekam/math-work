from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
import ast,contextlib,io,sys,json
from incident_factors import read,here
sys.path.insert(0,str(here.parent));from weighted_completion_verify import add,mul,rc
sys.path.insert(0,str(here.parent.parent/'global2'));from third_gap_complex_verify import restore
from sympy import primerange
def fadd(P,Q,p):
 if P is None:return Q
 if Q is None:return P
 x,y=P;u,v=Q
 if x==u and (y+v)%p==0:return None
 m=(3*x*x*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
 z=(m*m-x-u)%p;return z,(m*(x-z)-y)%p
def fmul(P,n,p):
 t=None
 while n:
  if n&1:t=fadd(t,P,p)
  n//=2
  if n:P=fadd(P,P,p)
 return t
def rank(A,l):
 m=[z[:] for z in A];r=0
 for i in range(len(A[0]) if A else 0):
  j=next((k for k in range(r,len(m)) if m[k][i]),None)
  if j is None:continue
  m[j],m[r]=m[r],m[j];c=pow(m[r][i],-1,l);m[r]=[a*c%l for a in m[r]]
  for k in range(r+1,len(m)):
   v=m[k][i];m[k]=[(x-v*y)%l for x,y in zip(m[k],m[r])]
  r+=1
 return r
def cert(pts,D):
 rows=[];rec=[]
 for p in primerange(7,1400):
  p=int(p);l=5
  if p%3!=2 or (p+1)%5 or (p+1)%25==0 or D%p==0:continue
  qs=[None if P[0].denominator%p==0 else tuple(x.numerator*pow(x.denominator,-1,p)%p for x in P) for P in pts]
  qs=[fmul(q,(p+1)//5,p) for q in qs];g=next((q for q in qs if q),None)
  if g is None:continue
  vs=[fmul(g,k,p) for k in range(5)];r=[vs.index(q) for q in qs]
  if rank(rows+[r],5)>len(rows):rows.append(r);rec.append([p,r])
  if len(rows)==len(pts):return rec
 return []
def run(ptsfile):
 rows=[tuple(F(int(t[2*k]),int(t[2*k+1])) for k in range(2)) for t in (l.split() for l in Path(ptsfile).read_text().splitlines()[1:13])]
 with contextlib.redirect_stdout(io.StringIO()):bounds=read(12)
 generated={};low_relations={}
 for i,j in [(0,1),(0,5)]:
  _,D,_=bounds[i,j];a,b=rows[i],rows[j];sc=rc((b[0]**3-a[0]**3)/D);assert sc
  def we(u,v):s=u*u+u*v+v*v;return 12*s,36*(u+v)*s
  ps=[we(b[k]/sc,a[k]/sc) for k in (0,1)];generated[100*i+j]=[D,ps,sc]
 for k,(_,ps,_) in generated.items():
  q0,q1=ps
  low_relations[k]={add(mul(q0,m),mul(q1,n)):(m,n) for m in range(-6,7) for n in range(-6,7)}
 for file in ['perp_rational.log','perp_eisenstein.log']:
  for line in (here/file).read_text().splitlines():
   if line.startswith('SOLUTION '):
    key,D,cl,M,a,b,X,Y,Z=ast.literal_eval(line[9:]);P=restore(M,a,b,X,Y,Z,D)
   elif line.startswith('SOLVED DIAGONAL '):
    key,D,(a,b,c),X,Y,Z=ast.literal_eval(line[16:]);v=F(a*X**3,c*Z**3)
    x,y=-F(4*a*b*X*Y,Z*Z),4*D*(2*v-1);bb=16*D*D
    P=((x**3+4*bb)/x**2,y*(1-8*bb/x**3))
   else:continue
   d,ps,sc=generated[key];assert d==D and P[1]**2==P[0]**3-432*D**2
   cf=cert(ps+[P],D)
   if cf:
    ps.append(P);print('INDEPENDENT TRANSVERSE NEW DIRECTION',key,'point',P,'rank',len(ps),'certificate',cf,flush=True)
   else:
    rel=next(((m,low_relations[key][mul(P,m)]) for m in (1,2,3,5) if mul(P,m) in low_relations[key]),None)
    if rel:print('exact relation multiple',rel[0],'of recovered point equals old combination',rel[1],'on core',key,flush=True)
    else:print('dependent or uncertified',key,'coordinate digits',len(str(P[0].numerator)),flush=True)
 for key,[D,ps,sc] in generated.items():
  print('result',key,D,'independent points',len(ps))
  if len(ps)>2:(here/f'perp_{key}_new.json').write_text(json.dumps({'d':str(D),'scale':str(sc),'points':[[str(x),str(y)] for x,y in ps]})+'\n')
if __name__=='__main__':run(sys.argv[1])

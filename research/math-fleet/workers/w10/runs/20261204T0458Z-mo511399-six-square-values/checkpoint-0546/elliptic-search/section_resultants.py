"""Classify rational constant k giving polynomial original x on generic sections, for low group words."""
import sympy as S
from pathlib import Path
import sys,json,time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import family_structure as f
k,u=f.K,f.U
def canon(x):return S.factor(S.cancel(x))
roots=[-S.Integer(1),canon(-1/f.b),canon(-1/f.c)]
def translated(x,j):
 if j==0:return canon(x)
 i=j-1;e=roots[i];return canon(e+(e-roots[(i+1)%3])*(e-roots[(i+2)%3])/(x-e))
def candidates(x):
 N,D=S.cancel(x).as_numer_denom()
 deg=S.degree(D,u)
 if deg<=0:return {'generic_x':str(S.factor(x)),'denom_degree':int(deg),'k':{}}
 # Only the (generic) squarefree part is needed to bound where cancellation can appear.
 den=S.Poly(D,u).sqf_part().as_expr()
 den=S.cancel(den).as_numer_denom()[0]
 res=S.factor(S.resultant(N,den,u))
 if res==0:raise ArithmeticError('uncancelled symbolic section')
 leading=S.Poly(D,u).LC()
 ks=set(S.ground_roots(res,k))|set(S.ground_roots(leading,k))
 poly={}
 for z in sorted(ks):
  if z==0 or abs(z)>=1:continue
  dz=D.subs(k,z);nz=N.subs(k,z)
  if dz==0:continue
  xx=S.factor(S.cancel(nz/dz))
  denz=xx.as_numer_denom()[1]
  if S.degree(denz,u)==0:poly[str(z)]=str(xx)
 return {'denom_degree':int(deg),'exceptional_rational_tested':[str(z) for z in sorted(ks)],'k':poly,'resultant_factors':[str(g) for g,_ in S.factor_list(res,k)[1]],'leading_denominator':str(S.factor(leading))}

def resolve(name):
 p,q=f.P,f.Q
 if name=='P':return p
 if name=='Q':return q
 if name=='2P':return f.plus(p,p)
 if name=='2Q':return f.plus(q,q)
 if name=='P+Q':return f.plus(p,q)
 if name=='P-Q':return f.plus(p,f.neg(q))
 if name=='2P+Q':return f.plus(f.plus(p,p),q)
 if name=='2P-Q':return f.plus(f.plus(p,p),f.neg(q))
 if name=='P+2Q':return f.plus(p,f.plus(q,q))
 if name=='P-2Q':return f.plus(p,f.neg(f.plus(q,q)))
 if name=='3P':return f.plus(p,f.plus(p,p))
 if name=='3Q':return f.plus(q,f.plus(q,q))
 if name in ('3P+Q','3P-Q'):return f.plus(resolve('3P'),q if '+' in name else f.neg(q))
 if name in ('P+3Q','P-3Q'):return f.plus(p,resolve('3Q') if '+' in name else f.neg(resolve('3Q')))
 if name in ('2P+2Q','2P-2Q'):
  z=resolve('P+Q' if '+' in name else 'P-Q');return f.plus(z,z)
 if name=='4P':return f.plus(resolve('2P'),resolve('2P'))
 if name=='4Q':return f.plus(resolve('2Q'),resolve('2Q'))
 raise KeyError(name)

if __name__=='__main__':
 out=Path(sys.argv[1]);packet={} if not out.exists() else json.loads(out.read_text())
 for name in sys.argv[2:]:
  if name in packet and len(packet[name])==4:continue
  X=resolve(name)[0]; rows=packet.get(name,{})
  for j in range(4):
   if str(j) in rows:continue
   x=translated(X,j);r=candidates(x);rows[str(j)]=r
   print(name,j,'generic' if 'generic_x' in r else r['k'],flush=True)
   packet[name]=rows;out.write_text(json.dumps(packet,indent=2)+'\n')

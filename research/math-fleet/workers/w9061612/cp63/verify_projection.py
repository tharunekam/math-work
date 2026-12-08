"""Two exact ternary distance-rank obstructions using half-angle substitution.
Usage: python verify_projection.py PENDING_INPUT CASE_NUMBER CP54_VERIFIER
"""
from pathlib import Path
from itertools import combinations,product
import hashlib,importlib.util,json,sys
import sympy as S

def check(row,n,tern):
 x,y,w=tern.V
 groups,intervals,options=tern.get_groups(row)
 out=[]
 for ranks in product(*options):
  ties=tern.eqs_for(ranks,groups)
  possible=[tern.factors(e.as_numer_denom()[0]) for _,_,_,e in ties]
  def force(f):
   normalized=S.Poly(f,*tern.V).monic()
   assert any(fs and len(fs)==1 and S.Poly(fs[0],*tern.V).monic()==normalized for fs in possible)
  if n==10:
   force(w*x*x-w+2*x);force(3*w*x*y+w-x-y)
   substitutions={w:2*x/(1-x*x), y:x*(1+x*x)/(1-7*x*x)}
   assert tern.box_nonzero(1-x*x) and tern.box_nonzero(1-7*x*x)
   variable=x;limit=S.Rational(1,4);sites=(0,1,2,3)
  else:
   force(w*y*y-w+2*y)
   substitutions={w:2*y/(1-y*y)}
   # For 0<y<3/5, w=2y/(1-y²)>2y. The bound w<3/5 gives y<3/10.
   variable=y;limit=S.Rational(3,10);sites=(1,2,6,8)
  lengths=[S.factor(tern.squared(f).subs(substitutions,simultaneous=True)) for f in groups]
  known={r:min([v for k,v in zip(ranks,lengths) if k==r],key=S.count_ops) for r in set(ranks)}
  fixed={key:r for r,keys in zip(ranks,groups.values()) for key in keys}
  labels=[]
  for i,j in combinations(sites,2):
   k=tern.ck(i,j)
   if k in fixed:labels.append(fixed[k])
   else:
    lo,hi=intervals[k];assert lo==hi;labels.append(lo)
  a,b,c,d,e,f=[known[r] for r in labels];A=a+b-d;B=a+c-e;C=b+c-f
  G=S.factor(8*a*b*c+2*A*B*C-2*a*C*C-2*b*B*B-2*c*A*A).as_numer_denom()[0]
  H=next(q for rank,i,j,e in ties if rank==2 and (q:=S.factor((lengths[i]-lengths[j])).as_numer_denom()[0])!=0).as_numer_denom()[0]
  if n==10:
   divisor=S.gcd(S.Poly(G,variable),S.Poly(H,variable)).as_expr()
  else:
   divisor=S.resultant(H,G,x)
  assert divisor!=0
  factors=[]
  for fac,power in S.factor_list(divisor)[1]:
   p=S.Poly(fac,variable,domain=S.QQ)
   if p.eval(0)==0:assert p.monic()==S.Poly(variable,variable,domain=S.QQ)
   else:assert p.count_roots(0,limit)==0
   factors.append([str(fac),int(power)])
  out.append({'ranks':ranks,'sites':sites,'quartet_ranks':labels,'angle_substitution':{str(u):str(v) for u,v in substitutions.items()},'parameter':str(variable),'open_upper_bound':str(limit),'surviving_equation_numerator':str(H),'gram_numerator':str(G),'gcd_or_resultant_factors':factors})
 return {'marked':row['J'],'mask':row['mask'],'word':row['word'],'assignments':out,'all_excluded':True}

if __name__=='__main__':
 data=Path(sys.argv[1]).read_bytes()
 assert hashlib.sha256(data).hexdigest()=='ea8248df64de72fdb5dd7601fcc32f0f1df6a45381d1e201f8ced6f1d7bad8b7'
 rows=[r for r in json.loads(data) if r['arity']==3];n=int(sys.argv[2])
 assert len(rows)==30 and n in (10,12)
 path=Path(sys.argv[3])
 assert hashlib.sha256(path.read_bytes()).hexdigest()=='c6954048d238da02a3e0ed50aa3aa5d7afdc7049a7898a58b7bf5a9dd67091ee'
 spec=importlib.util.spec_from_file_location('tern',path);tern=importlib.util.module_from_spec(spec);spec.loader.exec_module(tern)
 print(json.dumps(check(rows[n-1],n,tern),indent=2))

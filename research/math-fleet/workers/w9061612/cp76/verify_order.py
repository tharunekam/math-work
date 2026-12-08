"""Exact ordered ternary rank checks with a doubled middle angle and planar Gram determinants."""
from pathlib import Path
from itertools import combinations,product
from math import prod
import hashlib,importlib.util,json,sys
import sympy as S

def double_beta(row,gs,iv,ranks,tern):
 x,y,w=tern.V;E=tern.eqs_for(ranks,gs)
 target=S.Poly(w*y*y-w+2*y,*tern.V).monic()
 if not any(fs and len(fs)==1 and S.Poly(fs[0],*tern.V).monic()==target for fs in [tern.factors(e.as_numer_denom()[0]) for r,i,j,e in E]):return None
 sub={w:2*y/(1-y*y)}
 lengths=[S.factor(tern.squared(f).subs(sub)) for f in gs]
 constraints=[S.factor(lengths[i]-lengths[j]).as_numer_denom()[0] for r,i,j,e in E]
 constraints=[e for e in constraints if e!=0]
 if not constraints:return None
 H=min(constraints,key=S.count_ops)
 known={r:min([l for k,l in zip(ranks,lengths) if k==r],key=S.count_ops) for r in set(ranks)}
 fix={key:r for r,ks in zip(ranks,gs.values()) for key in ks}
 scale=S.Integer(1)
 for v in known.values():scale=S.lcm(scale,v.as_numer_denom()[1])
 nums={r:S.Poly(S.cancel(scale*v),x,y,domain=S.QQ) for r,v in known.items()}
 quartets=[]
 for sites in combinations(range(13),4):
  opts=[]
  for i,j in combinations(sites,2):
   key=tern.ck(i,j);lo,hi=iv[key];opts.append((fix[key],) if key in fix else tuple(range(lo,hi+1)))
  if all(r in nums for p in opts for r in p):quartets.append((prod(map(len,opts)),sites,opts))
 common=S.Poly(0,y,domain=S.QQ);records=[]
 cache={}
 for count,sites,opts in sorted(quartets):
  if count>4:continue
  union=S.Poly(1,y,domain=S.QQ)
  for pat in product(*opts):
   if pat not in cache:
    a,b,c,d,e,f=[nums[r] for r in pat];A=a+b-d;B=a+c-e;C=b+c-f
    gp=(8*a*b*c+2*A*B*C-2*a*C*C-2*b*B*B-2*c*A*A)
    fac=tern.factors(gp.as_expr())
    if fac is None:cache[pat]=S.Poly(0,y,domain=S.QQ)
    else:
     reduced=prod(fac);result=S.resultant(H,reduced,x)
     cache[pat]=S.Poly(result,y,domain=S.QQ).sqf_part()
   if cache[pat].is_zero:break
   union=union.lcm(cache[pat])
  else:
   new=common.gcd(union)
   if new==common:continue
   common=new;records.append({'sites':sites,'rank_choices':opts,'necessary_projected_gcd':str(S.factor(common.as_expr()))})
   for cut in (y,10*y-3):common=common.exquo(common.gcd(S.Poly(cut,y,domain=S.QQ)))
   if common.count_roots(0,S.Rational(3,10))==0:return {'substitution':'w=2y/(1-y²)','strict_bound':'0<y<3/10','rank_constraint':str(H),'gram_checks':records}
 return None
if __name__=='__main__':
 raw=Path(sys.argv[1]).read_bytes();n=int(sys.argv[2])
 assert hashlib.sha256(raw).hexdigest()=='ea8248df64de72fdb5dd7601fcc32f0f1df6a45381d1e201f8ced6f1d7bad8b7'
 rows=[r for r in json.loads(raw) if r['arity']==3];assert len(rows)==30 and 1<=n<=30
 path=Path(sys.argv[3])
 assert hashlib.sha256(path.read_bytes()).hexdigest()=='c6954048d238da02a3e0ed50aa3aa5d7afdc7049a7898a58b7bf5a9dd67091ee'
 spec=importlib.util.spec_from_file_location('tern',path);term=importlib.util.module_from_spec(spec);spec.loader.exec_module(term)
 row=rows[n-1];gs,iv,opts=term.get_groups(row);out=[]
 for ranks in product(*opts):
  proof=double_beta(row,gs,iv,ranks,term)
  if proof is None:proof=term.eliminate([e.as_numer_denom()[0] for _,_,_,e in term.eqs_for(ranks,gs)])
  out.append({'ranks':ranks,'certificate':proof})
 print(json.dumps({'marked':row['J'],'mask':row['mask'],'word':row['word'],'assignments':out,'all_excluded':all(r['certificate'] is not None for r in out)},indent=2))

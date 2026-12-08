"""Exact ordered ternary rank checks via the alpha, beta, gamma conic."""
from pathlib import Path
from itertools import combinations,product
from math import prod
import hashlib,importlib.util,json,sys
import sympy as S

def conic(row,gs,ranks,tern):
 zero=(0,0,0)
 def form(items):
  return tuple(sorted(items))
 def chord(a,b,c):
  return form([(zero,2),((-a,-b,-c),-2)])
 def mixed(a,b):
  return form([(zero,3),((-a,-b,0),2),((-a,0,0),-2),((0,-b,0),-2)])
 long=form([(zero,4),((-2,-2,0),-2),((-2,-1,0),4),((-2,0,0),-2),((0,-1,0),-4)])
 rank=dict(zip(gs,ranks));rc={form([(zero,1)]):8,chord(1,0,0):1,chord(0,1,0):2,chord(2,0,0):3,chord(0,0,1):3,long:3,mixed(2,1):6,mixed(1,1):7}
 if any(rank.get(f)!=r for f,r in rc.items()):return None
 # The two rank-3 chords imply gamma=2 alpha. The long squared length
 # is 4(sin(alpha+beta)-sin(alpha))² and equals 4sin²(alpha).
 # Since alpha<pi/6 and beta<pi/3, sine increases on this interval.
 # Put c=cos(alpha), h=cos(alpha+beta). Then h²=4c²-3 and h>0.
 # v=2c+h lies strictly between sqrt(3) and 3; (2c-h)*v=3.
 v=S.symbols('v');poly=lambda q:S.Poly(q,v,domain=S.QQ)
 c=(v+3/v)/4;h=(v-3/v)/2;cb=c*h+2*(1-c*c)
 # All squared lengths have the same positive scale 4v².
 values={i:poly(S.cancel(4*v*v*q)) for i,q in {1:2-2*c,2:2-2*cb,3:4*(1-c*c),6:h*h,7:3-2*c-2*cb+2*h,8:S.Integer(1)}.items()}
 fixed={k:r for r,ks in zip(ranks,gs.values()) for k in ks}
 bounds={(i,j):tuple(map(int,row['ranks'][2*(6*i+j-1):2*(6*i+j)])) for i in range(13) for j in range(1,7)}
 quartets=[]
 for sites in combinations(range(13),4):
  choices=[]
  for a,b in combinations(sites,2):
   key=tern.ck(a,b);lo,hi=bounds[key]
   choices.append((fixed[key],) if key in fixed else tuple(range(lo,hi+1)))
  if all(r in values for opts in choices for r in opts):quartets.append((prod(map(len,choices)),sites,choices))
 current=poly(0);records=[]
 for count,sites,choices in sorted(quartets):
  if count>12:continue
  union=poly(1);dets=[]
  for pat in product(*choices):
   a,b,c1,d,e,f=[values[r] for r in pat];A=a+b-d;B=a+c1-e;C=b+c1-f
   det=(8*a*b*c1+2*A*B*C-2*a*C*C-2*b*B*B-2*c1*A*A).primitive()[1]
   if det.is_zero:break
   union=union.lcm(det.sqf_part());dets.append([pat,[str(k) for k in det.all_coeffs()]])
  else:
   new=current.gcd(union)
   if new==current:continue
   current=new;records.append({'sites':sites,'rank_patterns_and_primitive_grams':dets,'gcd':str(current.as_expr())})
   p=current
   for boundary in (v*v-3,v-3):p=p.exquo(p.gcd(poly(boundary)))
   if p.count_roots(S.Rational(17,10),3)==0:return {'parameter':'v=2cos(alpha)+cos(alpha+beta)','open_domain':'sqrt(3)<v<3','quartets':records}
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
  proof=conic(row,gs,ranks,term)
  if proof is None:proof=term.eliminate([e.as_numer_denom()[0] for _,_,_,e in term.eqs_for(ranks,gs)])
  out.append({'ranks':ranks,'certificate':proof})
 print(json.dumps({'marked':row['J'],'mask':row['mask'],'word':row['word'],'assignments':out,'all_excluded':all(r['certificate'] is not None for r in out)},indent=2))

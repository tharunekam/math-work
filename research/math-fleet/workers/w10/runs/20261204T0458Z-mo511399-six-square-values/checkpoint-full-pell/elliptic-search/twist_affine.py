"""Degree-one twist polynomial sections when the two discriminant roots form one label."""
from pathlib import Path
import json,sympy as S
from pade_sections import labels
from conic_lines import k,v,C,r as rr,f,allowed,sqtest,Z,P,m
c=1+m*v*(v-Z)
delta=f(S.discriminant(C,rr))
vQ=(1+k)/(1-k)
places={'I':v-1,'O':v,'Z':v-Z,'P':v-P,'Q':v-vQ,'T':S.Poly(delta,v).monic().as_expr()}
def run():
 out=[]
 for base in labels():
  for j in range(3):
   L=[list(t) for t in base];L[j].append('T');t=[f(S.prod(places[w] for w in s)) for s in L];A,B,CC=t
   if any(S.degree(y,v)>1+i for i,y in enumerate(t)):continue
   zd=-A.subs(v,0)
   if S.degree(B,v)==2: rv=f(1/B.subs(v,0))
   else:rv=f(m/S.Poly(f(c*A-m*CC),v).nth(2))
   x=f(rv*A-1);bv=f(1+v*x);cv=f(1+c*x);errors=[]
   if S.degree(B,v)==2:errors.extend(S.Poly(f(bv-rv*B),v).all_coeffs())
   else:errors.append(f(S.discriminant(bv,v)))
   if S.degree(CC,v)==3:errors.extend(S.Poly(f(cv-rv*m*CC),v).all_coeffs())
   else:
    quo,rem=S.div(cv,CC,v);errors.extend(S.Poly(f(rem),v).all_coeffs());errors.append(f(S.discriminant(quo,v)))
   ps=[S.fraction(f(t))[0] for t in errors if t];gg=f(S.gcd_list(ps)) if ps else S.Integer(0)
   row=dict(label=[''.join(s) for s in L],x=str(x),gcd=str(gg),solutions=[])
   if gg:
    cand=sorted(t for t in S.ground_roots(gg,k) if allowed(t))
    row['candidates']=list(map(str,cand))
    for v0 in cand:
        xx=f(x.subs(k,v0))
        if sqtest(f(((1+x)*(1+v*x)*(1+c*x)/delta).subs(k,v0))):row['solutions'].append([str(v0),str(xx)])
   else:row['generic']=str(f((1+x)*(1+v*x)*(1+c*x)/delta))
   print(row,flush=True);out.append(row)
 return out
if __name__=='__main__':Path(__file__).with_name('twist-affine.json').write_text(json.dumps(run(),indent=2)+'\n')

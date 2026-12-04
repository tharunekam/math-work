"""Complete the mixed assignment of rational discriminant roots in degree one."""
from itertools import product,combinations
from pathlib import Path
import json,sympy as S
from conic_lines import f,sqtest,v
q=S.Symbol('q')
k=2/(2-q*q);Z=f(-(k+2)/k);P=f(1/(k*k));Q=f((1+k)/(1-k));m=f(k*k*(1-k)/(1+k));c=f(1+m*v*(v-Z))
A1=f(k*k-2*k-1);A0=f(k*k-1);D2=f(A1*A1-4*k*k);D1=f(2*A1*A0-4*(k*k-1));D0=f(A0*A0+8*k+8)
D=v*v*D2+v*D1+D0
eta=[f((-D1+s*8*(k+1)*q*k)/(2*D2)) for s in (-1,1)]
places=dict(I=1,O=0,Z=Z,P=P,Q=Q,L=eta[0],R=eta[1])
def choices(items):return [list(u) for n in range(len(items)+1) for u in combinations(items,n)]
def labels():
 for e1,e2,e3 in product(choices('I'),choices('OZ'),choices('PQ')):
  for a,b in product(range(3),repeat=2):
    if a==b:continue
    T=[e1+e2,e1+e3,e2+e3];T[a].append('L');T[b].append('R')
    if len(T[0])==1 and len(T[1]) in (0,2) and len(T[2]) in (1,3):yield T
def run():
 rows=[]
 for L in labels():
    xx,bb,cc=[f(S.prod(v-places[t] for t in T)) for T in L]
    if S.degree(bb,v)==2:rv=f(1/bb.subs(v,0))
    elif S.degree(cc,v)==3:rv=f(m/S.Poly(f(c*xx-m*cc),v).nth(2))
    else:
        zz=-xx.subs(v,0);rr=-cc.subs(v,0);cr=f(c.subs(v,rr));rv=f((cr-1)/(cr*(rr-zz)))
    x=f(rv*xx-1);bv=f(1+v*x);cv=f(1+c*x);err=[]
    if S.degree(bb,v)==2:err.extend(S.Poly(f(bv-rv*bb),v).all_coeffs())
    else:err.append(f(S.discriminant(bv,v)))
    if S.degree(cc,v)==3:err.extend(S.Poly(f(cv-rv*m*cc),v).all_coeffs())
    else:
        quo,rem=S.div(cv,cc,v);err.extend(S.Poly(f(rem),v).all_coeffs());err.append(f(S.discriminant(quo,v)))
    polys=[S.fraction(f(t))[0] for t in err if t];gg=f(S.gcd_list(polys)) if polys else S.Integer(0)
    row=dict(label=[''.join(s) for s in L],gcd=str(gg),solutions=[])
    if gg:
        cand=sorted(t for t in S.ground_roots(gg,q) if t>2);row['candidates']=list(map(str,cand))
        for s in cand:
            x0=f(x.subs(q,s));k0=f(k.subs(q,s))
            if sqtest(f(((1+x)*(1+v*x)*(1+c*x)/D).subs(q,s))):row['solutions'].append(dict(k=str(k0),x=str(x0)))
    else:row['generic']=str(f((1+x)*(1+v*x)*(1+c*x)/D))
    print(row,flush=True);rows.append(row)
 return rows
if __name__=='__main__':Path(__file__).with_name('twist-split-affine.json').write_text(json.dumps(run(),indent=2)+'\n')

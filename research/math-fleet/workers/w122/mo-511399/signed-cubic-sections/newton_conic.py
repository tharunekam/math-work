"""Classify the leading branches of each residual polynomial at m=sqrt(33)."""
from fractions import Fraction
from collections import Counter
from pathlib import Path
from conic_sections import P,Q,root,X
from conic_runge import div_order
import json,sys
import sympy as s
S=s.sqrt(33);K=s.QQ.algebraic_field(S);y=s.symbols('y');G=X*X-33
def edges(H):
    vals={i:div_order(p) for i,p in enumerate(H) if p};hull=[]
    for i,v in vals.items():
        while len(hull)>=2:
            j,k=hull[-2:]
            if (vals[k]-vals[j])*(i-k)<(v-vals[k])*(k-j):break
            hull.pop()
        hull.append(i)
    out=[]
    for i,j in zip(hull,hull[1:]):
        h=Fraction(vals[j]-vals[i],j-i);v=vals[i]-h*i
        ids=[k for k,a in vals.items() if a-h*k==v];co={}
        for k in ids:
            p=(H[k]//(G**vals[k]))%G;co[(k-i,)]=K.new([s.QQ(int(p[1])),s.QQ(int(p[0]))]) if p[1] else K.convert(int(p[0]))
        f=s.Poly.from_dict(co,y,domain=K)
        factors=[]
        for p,e in f.factor_list()[1]:
            pp=p.monic();co=[]
            for a in reversed(pp.all_coeffs()):
                a=s.expand(a);v=a.coeff(S);u=s.simplify(a-v*S);co.append([str(u),str(v)])
            factors.append(dict(degree=pp.degree(),multiplicity=e,coefficients=co))
        out.append(dict(left=i,right=j,slope=[h.numerator,h.denominator],min_order=[int((vals[i]-h*i).numerator),int((vals[i]-h*i).denominator)],factors=factors))
    return out
def run(n):
    rows=json.loads((root/f'five-conic-residuals-{n}.json').read_bytes());o=[]
    for j,r in enumerate(rows):o.append([j,edges(list(map(P,r['residual'])))])
    (root/f'five-conic-newton-{n}.json').write_text(json.dumps(o,separators=(',',':'))+'\n')
    hist=Counter(tuple((tuple(v['slope']),tuple((p['degree'],p['multiplicity']) for p in v['factors'])) for v in a) for j,a in o)
    for k,v in hist.items():print(v,k,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))

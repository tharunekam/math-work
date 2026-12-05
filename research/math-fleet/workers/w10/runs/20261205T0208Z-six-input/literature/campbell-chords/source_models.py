"""Recover each exact Campbell cubic from its saved contact and verify all marks."""
from pathlib import Path
from fractions import Fraction as Q
from math import gcd,isqrt
import json,sys
base=Path(__file__).resolve().parent.parent/'campbell'
sys.path.insert(0,str(base))
from contact import data
def build(xs,rho,roots):
    D,p2,p1,p0,E,K0,K1=data(xs);m,n=Q(rho).as_integer_ratio()
    F=[K0*m*m-2*m*n*E*p0+E**2*n*n,K1*m*m-2*m*n*(K0+E*p1)+2*E*p0*n*n,n*n*(K0+2*E*p1)-2*m*n*(K1+E*p2)-2*D*E*m*m,n*n*(K1+2*E*p2)+2*m*n*D*E]
    from sympy import factorint
    red=1
    for p,e in factorint(gcd(*F)).items():red*=p**(e//2)
    F=[int(i//red**2) for i in F]
    def v(x):return ((F[3]*x+F[2])*x+F[1])*x+F[0]
    assert len(set(roots))==3 and all(v(Q(r))==0 for r in roots)
    y=[isqrt(v(x)) for x in xs];assert all(a and a*a==v(x) for a,x in zip(y,xs))
    return dict(F=list(map(str,F)),roots=roots,xs=xs,ys=list(map(str,y)),rho=rho)
def main():
    rows=json.loads((base/'split-shapes-30.json').read_bytes())['controls']
    out=[build(r['xs'],r['rho'],r['roots']) for r in rows]
    out.append(build([3,4,11,16,30,38],'1',['-1/4','6','54/5']))
    print(json.dumps(out,separators=(',',':')))
if __name__=='__main__':main()

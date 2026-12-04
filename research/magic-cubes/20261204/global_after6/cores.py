"""Complete rational Mordell–Weil data for the unmarked moving row and column."""
from fractions import Fraction as F
from pathlib import Path
from sympy import primerange
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'global2'))
from low_index_seeds import points,primitive_certificates
from third_gap_specialize import data
from missing_corner import weierstrass
from third_gap_full import check

def core(a,b,k):
    indices=[1,2] if k==-8 else [1,-3]
    (aa,bb,cc,ee),scale,div,dv,fs,(lo,hi)=data(a,b,k,*indices)
    aa,bb,cc,ee=(F(t,div) for t in (aa,bb,cc,ee))
    dh=a**3-b**3
    gh=weierstrass(F(a),F(-b),F(dh))
    P=weierstrass(aa,-bb,dv);Q=weierstrass(cc,-ee,dv)
    assert all(y*y==x**3-432*d**2 for d,(x,y) in [(dh,gh),(dv,P),(dv,Q)])
    s=F(scale,div)
    gen=points(a,b,indices)
    assert (bb,ee,aa,cc)==(s*gen[lo][1],s*gen[lo][0],s*gen[hi][1],s*gen[hi][0])
    return dh,gh,dv,P,Q,s,bb,ee,aa,cc,indices

def mod(x,p):
    return int(x.numerator%p)*pow(int(x.denominator),-1,p)%p

def main():
    for a,b,k in [(35,34,-8),(5,2,9)]:
        dh,gh,dv,P,Q,s,bb,ee,aa,cc,ii=core(a,b,k)
        cap,cert=primitive_certificates(dh,tuple(int(c) for c in gh),F(a**3+b**3,dh))
        assert cert is not None
        print('seed',a,b,'scaled reference rows',(bb,ee),(aa,cc),'row generator indices',ii,'horizontal full generator cap',cap,cert,'vertical D',dv)
        out=Path(__file__).with_name(f'local_{a}_{b}.tsv')
        count=0
        with out.open('w') as o:
            for pp in primerange(7,6000):
                p=int(pp)
                if p%3!=1 or dh*dv%p==0:continue
                try:line=[mod(t,p) for t in [dh,*gh,dv,*P,*Q,s,bb**3]]
                except ValueError:continue
                if not line[-2]:continue
                print(p,*line,file=o);count+=1
                if count==125:break
        assert count==125
if __name__=='__main__':main()

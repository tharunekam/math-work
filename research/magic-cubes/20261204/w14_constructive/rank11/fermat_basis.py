"""Recover full Fermat basis by explicitly inverting the rational isogeny kernel."""
import sys
from data import *
sys.path.insert(0,str(here.parent))
from weighted_completion_verify import add,mul,rc
def linear(B,c):
    out=None
    for n,q in zip(c,B,strict=True):out=add(out,mul(q,int(n)))
    return out
def lift(q):
    x,y=q;r,s=rc(y+4*d),rc(y-4*d)
    assert r is not None and s is not None and r*s==x
    X,Y=24*d/(r-s),36*d*(r+s)/(r-s)
    b=-432*d*d
    assert Y*Y==X**3+b and ((X+4*b/X**2)/9,Y*(1-8*b/X**3)/27)==q
    return X,Y
def gp(M):return '['+';'.join(','.join(str(t) for t in r) for r in M.tolist())+']'
def get():
    k=H.T.lll();torsions=list(map(tors,k.tolist()))
    q=[lift(linear([*G,T],[*row,t])) for row,t in zip(k.tolist(),torsions)]
    return k,torsions,q
if __name__=='__main__':
    k,ts,q=get();gram=Matrix([[int(z) for z in l.split()] for l in (here/'gram.tsv').read_text().splitlines()])
    B=k*gram*k.T
    (here/'fermat_reduction.gp').write_text('G='+gp(B)+';U=qflllgram(G);print(U);print(U~*G*U);quit;\n')
    (here/'fermat_basis.tsv').write_text(''.join(f'{x} {y}\n' for x,y in q))
    print('11 dual preimages on full Fermat group; forward images agree exactly; kernel projection determinant',abs(k.det()))

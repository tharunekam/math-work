"""The three Fermat quotients attached to a moving weighted edge."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from weighted_completion_verify import rc,add,mul
HERE=Path(__file__).resolve().parent
lines=(HERE/'weighted_rank4_model.tsv').read_text().splitlines()
d=int(lines[0]);p0,p1,p2,*kernel=[tuple(map(F,l.split())) for l in lines[1:]]
T=(F(0),F(4*d));v=(p0[1]+4*d)/(8*d)
U=7*31*37*883*1063;c=U**2
betas=(980317,191611,39331)
classes=(F(c),c/v**2,c/(1-v)**2)
scales=[rc(d*cl/b) for cl,b in zip(classes,betas,strict=True)]
coeffs=[F(3,2)*cl/u**3 for cl,u in zip(classes,scales,strict=True)]
def lift(Q):
    x,y=Q;r,s=rc(y+4*d),rc(y-4*d)
    assert r is not None and s is not None and r*s==x
    X=24*d/(r-s);Y=36*d*(r+s)/(r-s)
    assert Y**2==X**3-432*d*d
    return X,Y
lifts=[lift(q) for q in kernel]
def native_basis(beta):
    hdr='d'+str(beta)+' '
    row=next(l for l in (HERE.parent/'global_after6/high_incident_basis.log').read_text().splitlines() if l.startswith(hdr))
    data=list(map(int,row.split()[7:]));out=[]
    for x,y,z in zip(data[::3],data[1::3],data[2::3],strict=True):
        a,b=4*F(x,z),8*F(y,z)+4
        assert b*b==a**3-432*beta*beta
        out.append((a,b))
    assert len(out)==4
    return out
bases=[native_basis(b) for b in betas]
def indices(D):
    return [z for z in product(range(-D,D+1),repeat=4) if next((i for i in z if i),0)>0]
def linear(G,n):
    P=None
    for a,g in zip(n,G,strict=True):P=add(P,mul(g,a))
    return P

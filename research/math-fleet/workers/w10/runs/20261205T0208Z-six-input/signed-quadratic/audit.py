"""Independent Newton interpolation, branch discriminants and exact overlap accounting."""
from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from itertools import product
from math import gcd,isqrt,lcm,prod
from pathlib import Path
import json

out=Path(__file__).resolve().parent
def mul(x,y):
    z=[0]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):z[i+j]+=a*b
    return z
def val(pol,x):return sum(c*x**j for j,c in enumerate(pol))
def newton(X,Y):
    dd=list(Y);poly=[Q(0)]*5;t=[1]
    for k in range(5):
        for j,c in enumerate(t):poly[j]+=dd[0]*c
        t=mul(t,[-X[k],1])
        dd=[Q(dd[i+1]-dd[i],X[i+k+1]-X[i]) for i in range(len(dd)-1)]
    assert all(val(poly,x)==y for x,y in zip(X,Y))
    return poly
def deform(F,X,Y,u,v):
    h=[v,u,1];H=newton(X,[y*val(h,x) for x,y in zip(X,Y)])
    s=-2*H[4];G=[f+2*s*t+s*s*b for f,t,b in zip(list(F)+[0],H,mul(h,h))]
    assert G.pop()==0
    yy=[y+s*val(h,x) for x,y in zip(X,Y)]
    assert all(val(G,x)==y*y for x,y in zip(X,yy))
    return G,yy,s

rows=json.loads((out.parent/'published/table.json').read_text())
Gtab=json.loads((out/'grid.json').read_text());Ptab=json.loads((out/'param.json').read_text());Btab=json.loads((out/'branch.json').read_text())
small=sorted({Q(n,d) for n in range(-9,10) for d in range(1,4)})
def ingrid(u,v):
    D=lcm(u.denominator,v.denominator)
    return D<=4 and max(abs(u*D),abs(v*D))<=32
total=Counter();calibration=[];nontriv=[];grid_survive=[]
for z,row in enumerate(rows):
    X,ys=zip(*row['marks']);abc=row['abc'];F=reduce(mul,([1,a] for a in abc),[1]);a,b,c=abc
    for j in range(16):
        Y=[v*(-1 if k and j>>(k-1)&1 else 1) for k,v in enumerate(ys)]
        Ls=[newton(X,[y*x**k for x,y in zip(X,Y)]) for k in range(3)]
        L=lcm(*(c.denominator for p in Ls for c in p));E=[[int(a*L) for a in p] for p in Ls]
        E0,E1,E2=E;A,B,C=[r[4] for r in E];forms=[z,j];stats=Counter();branch=set()
        for n in range(1,10001):
            M=4*prod(1+n*x for x in X);P=(n-a)*(n-b)*(n-c);J=n*B+A;K=n*C+B
            aa=M*A*J;bb=-M*(B*J+A*K);cc=M*B*K-L*L*P*n**3
            if not aa:
                if bb:ts={Q(-cc,bb)}
                else:assert cc;ts=set()
            else:
                dd=bb*bb-4*aa*cc
                if dd<0 or (g:=isqrt(dd))**2!=dd:continue
                ts={Q(-bb+g,2*aa),Q(-bb-g,2*aa)}
            for t in ts:
                r=-Q(1,n);u=-r-t;v=r*t;branch.add((u,v))
                stats['rational_other_roots']+=1;total['source_slope' if n in abc else 'new_slope']+=1
                Fp,y2,s=deform(F,X,Y,u,v);assert val(Fp,r)==0
                if not s:stats['trivial_scalar']+=1;continue
                k=Fp[0]
                if k<=0 or isqrt(k.numerator)**2!=k.numerator or isqrt(k.denominator)**2!=k.denominator:
                    stats['origin_failure']+=1;continue
                assert any(v<=0 or (v/k).denominator!=1 for v in Fp[1:]);stats['coefficient_failure']+=1
        expected=Btab['forms'][16*z+j]['counts'].copy();expected.pop('tested');assert dict(stats)==expected
        total['unique_branch_parameters']+=len(branch)
        param=set();tested=Counter()
        for v0,kk in product(small,repeat=2):
            alpha=Q(E1[0],B)
            beta=Q(E2[0]+E0[0]*v0,L)-alpha*Q(C+A*v0,L)
            d=kk**2-4*v0**2+4*alpha
            if not d:continue
            ell=(-4*beta-2*kk)/d;u0=Q(L*ell-C-A*v0,B);param.add((u0,v0))
            if not (kk*ell+1):tested['zero_origin']+=1
            if len(calibration)==z and j==0 and ell and kk*ell+1:
                newF,newY,_=deform(F,X,Y,u0,v0);K=1+kk*ell;assert newF[0]==K*K
                normal=[c/(K*K) for c in newF];Yp=[yy/K for yy in newY]
                back,Yback,_=deform(normal,X,Yp,u0,v0)
                assert [w/back[0] for w in back]==F and [y*K for y in Yback]==Y
                calibration.append(dict(row=z,abc=abc,u=str(u0),v=str(v0),origin_root=str(K),input_marks=X,returned_signed_ordinates=Y))
        assert tested['zero_origin']==Ptab['forms'][16*z+j]['counts'].get('origin_failure',0)
        total['unique_origin_param']+=len(param);total['param_grid_intersection']+=sum(ingrid(*p) for p in param)
        total['branch_grid_intersection']+=sum(ingrid(*p) for p in branch);total['branch_param_intersection']+=len(branch&param)
        total['triple_intersection']+=sum(ingrid(*p) for p in branch&param)
        # Independent evaluation of grid squarehood, comparing the cleared equation as one difference.
        ng=0;n0=0
        for D in range(1,5):
            Ws=L*D*D
            for U in range(-32,33):
                h0=D*E2[4]+U*E1[4];g0=D*E2[0]+U*E1[0]
                for V in range(-32,33):
                    if gcd(gcd(U,V),D)>1:continue
                    ell=h0+V*E0[4];Ht=g0+V*E0[0]
                    if not ell:n0+=1;continue
                    rad=(Ws-2*ell*V)**2+4*ell*(Ws*V-Ht*D*D)
                    if rad>0 and isqrt(rad)**2==rad:
                        uu,vv=Q(U,D),Q(V,D);ff,yy,_=deform(F,X,Y,uu,vv)
                        assert ff[0]==Q(rad,Ws**2)
                        assert any(g<=0 or (g/ff[0]).denominator!=1 for g in ff[1:])
                        grid_survive.append(dict(form=forms,u=str(uu),v=str(vv),K=str(Q(isqrt(rad),Ws))))
                        ng+=1
        exp=Gtab['forms'][16*z+j]['counts'];assert ng==exp.get('coefficient_failure',0) and n0==exp.get('trivial_scalar',0)
assert len(calibration)==12 and len(grid_survive)==8
total['grid_unique_parameters']=Gtab['statistics']['tested']
total['unique_all_forms_and_parameters']=sum(total[k] for k in ['grid_unique_parameters','unique_origin_param','unique_branch_parameters','triple_intersection'])-sum(total[k] for k in ['param_grid_intersection','branch_grid_intersection','branch_param_intersection'])
(out/'audit.json').write_text(json.dumps(dict(counts=total,grid_origin_squares=grid_survive,involutive_controls=calibration),indent=2)+'\n')
print(total)

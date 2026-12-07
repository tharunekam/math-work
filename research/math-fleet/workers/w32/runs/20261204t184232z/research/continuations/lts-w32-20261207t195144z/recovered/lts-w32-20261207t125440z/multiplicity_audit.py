"""Independent rational Fraction replay, not a Lean receipt."""
from fractions import Fraction as F
from collections import Counter,defaultdict
from math import gcd,lcm
import json

def roots(q): return [i for i in range(q) if (i*i-1)%q==0]
def root_audit():
    total=0;maxratio=F(0);maxq=0;maxrho=0
    for q in range(1,4097):
        rho=len(roots(q));total+=rho;effective=q//gcd(q,2)
        assert rho*rho<=9*effective
        if F(rho*rho,effective)>maxratio:maxratio=F(rho*rho,effective);maxq=q;maxrho=rho
    return dict(moduli=4096,rootResidues=total,max_q=maxq,max_rho=maxrho,max_ratio_squared=str(maxratio))

def audit(name,r,heights,x):
    heights=list(map(lambda pair:F(*pair),heights));m=len(heights);b=r//2;n=m*b
    classes=Counter(a%1 for a in heights);M=max(classes.values())
    A=[];B=[]
    for j,h in enumerate(heights):
        for k in range(r):
            ((B if (j+k)%2 else A)).append((x[j],h+k,j))
    assert len(A)==len(B)==n and len({p[:2] for p in A+B})==2*n
    all_values=set();mins=[];group_count=0;comparisons=0
    for left,right in [(A,B),(B,A)]:
        for xp,yp,jp in left:
            groups=defaultdict(lambda:defaultdict(set))
            for xq,yq,jq in right:
                dy=yq-yp;d=(xq-xp)**2+dy*dy;offset=heights[jq]-heights[jp]
                q=offset.denominator;a=offset.numerator;key=(q,a*a%q)
                assert d.denominator==q*q and d.numerator%q==a*a%q
                groups[key][jq].add(d);all_values.add(d);comparisons+=1
            pin=set()
            for (q,_),columns in groups.items():
                group_count+=1;s=len(columns);ng=b*s;eff=q//gcd(q,2)
                assert s*s<=9*M*M*eff
                hist=Counter(v for vals in columns.values() for v in vals)
                mass=sum(hist.values());energy=sum(k*k for k in hist.values())
                assert 2*mass>=ng and len(hist)*energy>=mass*mass
                delta=energy-2*ng-s*(s-1)
                if delta>0:assert delta*delta*eff<=(2*(r-1)*s*(s-1))**2
                assert pin.isdisjoint(hist);pin.update(hist)
            assert 4*len(pin)*(2*b+m+6*M*(r-1))>=n*b
            mins.append(len(pin))
    return dict(name=name,m=m,r=r,n=n,M=M,common_denominator=lcm(*(a.denominator for a in heights)),distinct_residues=len(classes),full_palette=len(all_values),pin_min=min(mins),pin_max=max(mins),pins=len(mins),mixed_pairs=comparisons//2,groups=group_count,energyChecks=group_count)

def scopes():
    return [
      ('distinct-prime',8,[(i,17) for i in range(8)],list(range(8))),
      ('distinct-divisors',12,[(i,12) for i in range(12)],list(range(12))),
      ('odd-CRT-sign-roots',16,[(a,1155) for a in roots(1155)],list(range(16))),
      ('even-CRT-sign-roots',8,[(a,240) for a in roots(240)],list(range(16))),
      ('varying-denominators',12,[(1+(i+2)*(i%3-1),i+2) for i in range(12)],[i*i+i for i in range(12)]),
      ('repeated-classes',10,[(i%5+7*(i%3),7) for i in range(10)],list(range(10))),
      ('integer-heights',8,[(i*i%7-3,1) for i in range(12)],list(range(12))),
      ('three-denominator-families',12,[(i//3+1,[11,13,17][i%3]) for i in range(20)],list(range(20))),
      ('tall-signed-rational',20,[((-1)**i*(i+1),i+7) for i in range(6)],list(range(6))),
      ('repeated-CRT-roots',10,[(roots(360)[i%len(roots(360))]+360*(i%3),360) for i in range(18)],list(range(18)))
    ]

if __name__=='__main__':
    root=root_audit();res=[audit(*s) for s in scopes()]
    expected=[(56,20,32,416),(132,42,72,864),(870,124,128,4096),(365,62,64,1536),(762,69,72,1644),(195,37,50,380),(61,16,38,96),(1718,101,120,4020),(301,55,60,720),(594,83,90,2160)]
    assert [(x['full_palette'],x['pin_min'],x['pin_max'],x['groups']) for x in res]==expected
    assert root==dict(moduli=4096,rootResidues=23094,max_q=24,max_rho=8,max_ratio_squared='16/3')
    with open('multiplicity-audit.json','w') as f:json.dump(dict(rootCount=root,groups=res),f,indent=2)
    print(json.dumps(dict(rootCount=root,groups=res),indent=2))

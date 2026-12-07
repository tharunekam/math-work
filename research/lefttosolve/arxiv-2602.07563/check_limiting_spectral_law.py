"""Exact cross-checks for the slit lift and closed CDF (standard library)."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(next(p for p in (here/'circle-family',here.parent/'wastlund-circle-family')
    if (p/'independent_anchor_schur.py').is_file())))
from independent_anchor_schur import numerator,schur

def ev(p,x):
    v=0
    for c in reversed(p):v=x*v+c
    return v

def log1p_bounds(z):
    # log(1+z)=2 sum h^(2j+1)/(2j+1), h=z/(2+z).
    h=z/(2+z);n=50
    lo=2*sum(h**(2*j+1)/(2*j+1) for j in range(n))
    return lo,lo+2*h**(2*n+1)/((2*n+1)*(1-h*h))

def closed(p,q,t):
    D=(1-p*t)*(1-q*t);z=p*q*t*(1-t)/D
    if not z:return [(1-t)**2/D]*2
    return [(1-t)**2/D*2*((1+z)*v-z)/z**2 for v in log1p_bounds(z)]

def direct(p,q,t):
    # Original untransformed triangle slices. Their lengths increase in x:
    # positive numerator rises, positive denominator falls. Left and right
    # sums therefore enclose the true integral without sampling randomness.
    a=t*(1-q)/(1-q*t);N=256
    def height(i):
        x=a+(1-a)*F(i,N);b=1-q+q*x
        return (x-t*b)/(1-p*t*b)
    vals=[height(i) for i in range(N+1)];assert vals[0]==0
    assert all(x<=y for x,y in zip(vals,vals[1:]))
    return [2*(1-a)/N*sum(v) for v in (vals[:-1],vals[1:])]

def run():
    lift=[]
    for k,m,n in [(3,3,3),(4,5,6),(5,5,5),(5,6,13),(6,7,9)]:
        p=numerator(k,m,n);d=len(p)-1
        g=[0]*(2*d+1)
        for j,c in enumerate(p):
            for h in range(2*(d-j)+1):
                g[j+h]+=c*4**j*comb(2*(d-j),h)
        assert g==g[::-1]
        for w in [F(-1,3),F(1,4),F(2,3)]:
            assert ev(g,w)==(1+w)**(2*d)*ev(p,4*w/(1+w)**2)
        counts={}
        for r in [F(1,2),F(3,4),F(9,10)]:
            counts[str(r)]=schur(g,r)['interior']
        assert sorted(counts.values())==list(counts.values())
        lift.append(dict(k=k,m=m,n=n,degree=d,exterior_ellipse_eigenvalues=counts))
    CDF=[]
    for p in map(F,[0,'1/3',1]):
        for q in map(F,[0,'2/3',1]):
            for t in map(F,['1/8','1/4','1/2','3/4','7/8']):
                lo,hi=closed(p,q,t);A,B=direct(p,q,t);C,E=direct(q,p,t)
                assert max(A,C)<=lo<=hi<=min(B,E) and hi-lo<F(1,10**8)
                CDF.append([str(p),str(q),str(t),int(lo*10**8),int(hi*10**8)])
    receipt=dict(description='Exact checks only; not a Lean verdict or the general proof.',
        lifted_original_polynomials=lift,cdf_columns=['p','q','t','floor(1e8*lower)','floor(1e8*upper)'],
        cdf_enclosures=CDF)
    (here/'LIMITING_SPECTRAL_LAW_CHECK.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(len(lift),'palindromic lifts,',sum(len(a['exterior_ellipse_eigenvalues']) for a in lift),
          'exact Schur counts,',len(CDF),'closed-law comparisons verified')
if __name__=='__main__':run()

"""Check the quartic/quintic exclusion by exact resultants, continuity, and an independent Pell orbit."""
from fractions import Fraction
from pathlib import Path
from math import isqrt,gcd,lcm
import json
from flint import fmpz_mpoly_ctx, fmpz_poly as P, fmpq_poly as Q, fmpq
from check_conic import pell_two_steps
from conic_branches import isolate

root=Path(__file__).resolve().parent
ctx=fmpz_mpoly_ctx.get(('m','x'))
m,x=ctx.gens();T=P([0,1]);G=T*T-33
def read(name):return json.loads((root/name).read_bytes())
def as_bivariate(H):
    return ctx.from_dict({(i,j):int(c) for j,p in enumerate(H) for i,c in enumerate(p.coeffs()) if c})
def as_univariate(f):
    co=f.to_dict();assert all(j==0 for i,j in co)
    return P([int(co.get((i,0),0)) for i in range(1+max((i for i,j in co),default=-1))])
def as_vector(f):
    co=f.to_dict()
    return [P([int(co.get((i,j),0)) for i in range(1+max((k for k,h in co if h==j),default=-1))]) for j in range(1+max(j for i,j in co))]
def value(H,n,d):
    deg=len(H)-1
    return sum((Q(c)*n**i*d**(deg-i) for i,c in enumerate(H)),start=Q([]))
def strip(c):
    c=Q(c).numer()
    assert c
    while c%G==0:c//=G
    return c
def stable(c,k):
    # The Möbius map (a+bz)/(1+z) covers the open rational interval (a,b).
    # Its transformed polynomial has no positive real zero if all coefficients share a sign.
    if c.degree()==0:return True
    q=1<<k;num=isqrt(33*q*q);left=num-1;right=num+1
    # Taylor coefficients around left/q followed by the Bernstein basis transform.
    n=c.degree();shift=P([int(c[i])*q**(n-i) for i in range(n+1)])(P([left,2]))
    # The coefficient of z^j in (1+z)^n*shift(z/(1+z)).
    from math import comb
    sign=1 if shift[0]>0 else -1
    if not shift[0]:return False
    for j in range(1,n+1):
        v=sum(shift[i]*comb(n-i,j-i) for i in range(j+1))
        if sign*v<=0:return False
    return True
def limit(polys):
    k=4
    for c in polys:
        c=strip(c)
        while not stable(c,k):k*=2
    # Intervals need not be nested for successive dyadic exponents. Recheck all at the final exponent.
    while not all(stable(strip(c),k) for c in polys):k*=2
    return k
def qvalue(p,z):
    a=fmpq(0)
    for c in reversed(p.coeffs()):a=a*z+c
    return a
def signs_at(seq,z):
    ss=[]
    for a in seq:
        q=a.leading_coefficient() if z is None else a(z)
        if q:ss.append(1 if q>0 else -1)
    return sum(a!=b for a,b in zip(ss,ss[1:]))
def tarski(H,F,a,b):
    V=(H.derivative()*F)%H;seq=[H]
    if V:seq.append(V)
    while len(seq)>1:
        v=-(seq[-2]%seq[-1])
        if not v:break
        seq.append(v)
    return signs_at(seq,a)-signs_at(seq,b)
def prove(n,idx,row,edges,cluster,family):
    raw=list(map(P,row['residual']));raw_poly=as_bivariate(raw)
    pol=raw_poly//raw_poly.gcd(raw_poly.derivative(1));H=as_vector(pol)
    guards=[H[-1],as_univariate(pol.resultant(pol.derivative(1),1)),value(H,Q([1]),Q([2]))]
    band=[];Bgrid=0
    for edge in edges:
        if edge['slope'][1]!=1 or edge['slope'][0]<0:continue
        for factor in edge['factors']:
            if factor['degree']!=1 or factor['multiplicity']!=1:continue
            info=isolate(raw,edge,factor)
            if info is None:continue
            # Only the center and width are supplied by the interpolation construction.
            # The proof below checks that these arbitrary rational functions isolate the roots.
            center,D,w,_,_,_=info;h=edge['slope'][0];assert D==Q(G)**h
            dm=int(center.denom());L=dm*32**h
            A=center
            for i in range(h+1):
                A,r=divmod(A,Q(G));assert r.degree()<=1 and all((L*c).q==1 for c in r.coeffs())
            assert not A
            b=int(L*r[1]);integer_gap=isqrt(14*abs(b)*(12*abs(b)+2))+1
            Bgrid=max(Bgrid,integer_gap)
            if b:assert 4*L*(12*abs(b)+2)*w<=1
            else:
                assert 2*L*w<=1
                direct=value(H,center,D)
                if direct:guards.append(direct)
                else:assert any(center*Q(family['input_denominator'])==D*Q(p) for p in family['inputs'])
            ends=[center-w*D,center+w*D]
            for z in ends:
                guards.extend([value(H,z,D),2*z-D])
            for K,V,_,_ in band:
                for z in ends:
                    for ww in K:guards.append(z*V-ww*D)
            band.append((ends,D,center,w))
    N=None
    if cluster:
        d=cluster['d'];ps=list(map(P,cluster['auxiliary']));assert all(p.degree()<=2*(d-j) for j,p in enumerate(ps))
        N=[p*G**j for j,p in enumerate(ps)];Npoly=as_bivariate(N);den=G**d;denpoly=as_bivariate([den]);L=32**d
        for pp in (Npoly,L*Npoly+denpoly,L*Npoly-denpoly):
            guards.append(as_univariate(pol.resultant(pp,1)))
        guards.append(value(H,Q([1]),Q(G*G)))
        for ends,D,c,w in band:
            for z in ends:guards.append(z*Q(G*G)-D)
    k=limit(guards);q=1<<k;num=isqrt(33*q*q);z=fmpq(2*num-1,2*q)
    assert 0<z and z*z<33
    h0=Q([qvalue(p,z) for p in H]);assert h0.degree()==len(H)-1 and h0.gcd(h0.derivative()).degree()==0
    half=fmpq(1,2);bound=None if N is None else 1/(z*z-33)**2
    intervals=[]
    for ends,D,_,_ in band:
        pair=[qvalue(a,z)/qvalue(D,z) for a in ends]
        assert pair[0]>half and pair[1]>pair[0] and tarski(h0,Q([1]),*pair)==1
        if bound is not None:assert pair[0]>bound
        intervals.append(pair)
    intervals.sort();assert all(a[1]<b[0] for a,b in zip(intervals,intervals[1:]))
    if N is None:assert tarski(h0,Q([1]),half,None)==len(intervals)
    else:
        aux=Q([qvalue(p,z) for p in N]);g=z*z-33
        test=Q([g**(2*d)])-(L*aux)**2
        assert bound>half and tarski(h0,Q([1]),bound,None)==len(intervals)
        assert tarski(h0,test,half,bound)==tarski(h0,Q([1]),half,bound)
    B=max(Bgrid,isqrt(7*q)+1);pts=pell_two_steps(B);finite=0
    for u,v,delta,t,s in pts:
        mark=[0,t,(21*t+13-3*s)//2,4*t+1,(21*t+13+3*s)//2,(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)]
        # Use the original coefficients at each finite parameter, including any repeated factors.
        hh=Q([qvalue(p,fmpq(u,v)) for p in raw]).numer();assert hh
        for a in mark:
            fac=P([-a,1])
            while hh.degree()>0 and not hh%fac:hh//=fac
        if hh.degree()>0:
            content,factors=hh.factor()
            product=P([int(content)])
            for fac,e in factors:
                product*=fac**e
                if fac.degree()==1:
                    a,b=int(fac[0]),int(fac[1])
                    assert a%b or -a//b<=0
            assert product==hh
        finite+=1
    return [n,idx,len(guards),k,B,finite,len(band),bool(cluster)]
def run():
    fam=read('five-conic-family.json');out=[]
    progress=root/'higher-independent.jsonl'
    previous={(r[0],r[1]):r for r in map(json.loads,progress.read_text().splitlines())} if progress.exists() else {}
    for n in (5,6):
        rows=read(f'five-conic-residuals-{n}.json');edges=dict(read(f'five-conic-newton-{n}.json'))
        clusters={r['id']:r for r in map(json.loads,(root/f'five-conic-cluster-{n}.jsonl').read_text().splitlines())}
        for j,row in enumerate(rows):
            res=previous.get((n,j))
            if res is None:
                res=prove(n,j,row,edges[j],clusters.get(j),fam)
                with progress.open('a') as f:f.write(json.dumps(res,separators=(',',':'))+'\n')
            out.append(res);print(*res,flush=True)
    assert len(out)==128
    (root/'higher-independent.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':run()

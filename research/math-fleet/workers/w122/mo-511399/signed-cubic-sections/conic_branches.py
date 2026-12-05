"""Exclude integral roots by isolating positive real branches at the Pell endpoint."""
from math import isqrt
from fractions import Fraction
import json
import sys
from flint import fmpq, fmpq_poly as Q, fmpz_poly as P
from conic_divisors import g0,hval,pell,marks
from conic_runge import div_order
from conic_sections import root

G=Q(g0)
def sign_at_endpoint(poly):
    """Certify the sign on a dyadic interval containing all sufficiently large Pell parameters."""
    if not poly:return 0,0
    p=Q(poly).numer();e=div_order(p);p//=g0**e;d=p.degree();k=3
    while True:
        den=1<<k;num=isqrt(33*den**2)
        shifted=P([int(p[i])*den**(d-i) for i in range(d+1)])(P([num,1]))
        if abs(shifted[0])>sum(abs(a) for a in shifted.coeffs()[1:]):
            s=1 if shifted[0]>0 else -1
            return (-s if e%2 else s),isqrt(7*den)+1
        k*=2
def trim(A):
    while A and not A[-1]:A.pop()
    return A
def count_above_half(H):
    chain=[H,[i*H[i] for i in range(1,len(H))]];B=0
    while chain[-1]:
        A=chain[-2].copy();V=chain[-1];steps=0
        while len(A)>=len(V):
            pos=len(A)-len(V);lc=A[-1];A=[a*V[-1] for a in A]
            for i,b in enumerate(V):A[pos+i]-=lc*b
            trim(A);steps+=1
        if not A:break
        if steps%2:A=[a*V[-1] for a in A]
        g=A[0]
        for a in A[1:]:g=g.gcd(a)
        s,bb=sign_at_endpoint(g);B=max(B,bb)
        chain.append([-s*(a//g) for a in A])
    half=[];infty=[]
    for v in filter(bool,chain):
        a,ba=sign_at_endpoint(sum((p*2**(len(v)-1-i) for i,p in enumerate(v)),start=P()))
        b,bb=sign_at_endpoint(v[-1]);B=max(B,ba,bb)
        if a:half.append(a)
        if b:infty.append(b)
    def changes(v):return sum(a!=b for a,b in zip(v,v[1:]))
    return changes(half)-changes(infty),B
def evaluate(H,N,D):
    return sum((Q(p)*N**i*D**(len(H)-1-i) for i,p in enumerate(H)),start=Q([]))
def lift(H,edge,factor):
    h=edge['slope'][0];e=edge['min_order'][0];U=[]
    for i,p in enumerate(H):
        power=e+h*i
        if power>0:
            q,r=divmod(Q(p),G**power);assert not r
        else:q=Q(p)*G**(-power)
        U.append(q)
    y=Q([-fmpq(z) for z in factor['coefficients'][0]]);last=y
    der=sum((i*U[i]*y**(i-1) for i in range(1,len(U))),start=Q([]))
    common,inv,_=der.xgcd(G);assert common==1
    for j in range(1,h+1):
        val=sum((p*y**i for i,p in enumerate(U)),start=Q([]))
        c,r=divmod(val,G**j);assert not r
        last=(-c*inv)%G;y+=last*G**j
    return y,h,last
def isolate(H,edge,factor):
    y,h,last=lift(H,edge,factor);D=G**h;L=int(y.denom())*32**h;b=last[1]*L
    assert b.q==1
    b=int(b);w=fmpq(1,4*L*(12*abs(b)+2)) if b else fmpq(1,2*L)
    B=isqrt(14*abs(b)*(12*abs(b)+2))+1 if b else 0
    s,bb=sign_at_endpoint(y-(fmpq(1,2)+w)*D)
    if s*(-1)**h<=0:return None
    a,lo=sign_at_endpoint(evaluate(H,y-w*D,D));c,hi=sign_at_endpoint(evaluate(H,y+w*D,D));assert a*c<0
    middle=evaluate(H,y,D);exact=not middle
    _,bm=sign_at_endpoint(middle) if not b else (0,0)
    return y,D,w,max(B,bb,lo,hi,bm),exact,b
def known(y,D,fam):
    return [i for i,p in enumerate(fam['inputs']) if y*Q(fam['input_denominator'])==D*Q(p)]
def analyze(H,edges,fam):
    count,B=count_above_half(H);bands=[];sections=[]
    for edge in edges:
        h,d=edge['slope']
        if d!=1 or h<0:continue
        for f in edge['factors']:
            if f['degree']!=1 or f['multiplicity']!=1:continue
            band=isolate(H,edge,f)
            if not band:continue
            y,D,w,bb,exact,b=band;B=max(B,bb)
            for z,E,w2 in bands:
                n=y*E-z*D
                s,ba=sign_at_endpoint(n-(w+w2)*D*E);ss,bc=sign_at_endpoint(n+(w+w2)*D*E);assert s*ss>0
                B=max(B,ba,bc)
            if exact:
                ids=known(y,D,fam);assert ids and not b;sections+=ids
            bands.append((y,D,w))
    assert count>=len(bands)
    out=dict(count=count,covered=len(bands),cutoff=B)
    if count!=len(bands):return out
    pts=pell(B);height=max(p.degree() for p in H);hits=[]
    for u,v,delta,t,s in pts:
        p=P([hval(z,u,v,height) for z in H]);assert p
        for x,e in p.roots():
            x=int(x)
            if x>0 and x not in marks(t,s):
                F=(1+x)*(1+(12*t+7)*x)*(1+(12*t*t+19*t+8)*x)
                assert isqrt(F)**2==F
                hits.append([t,x])
    return dict(**out,parameters=len(pts),known_sections=sections,new_positive=hits)
def run(n):
    def read(f):return json.loads((root/f).read_bytes())
    rows=read(f'five-conic-residuals-{n}.json');edges=dict(read(f'five-conic-newton-{n}.json'));fam=read('five-conic-family.json')
    path=root/f'five-conic-bands-{n}.jsonl'
    done={r['id'] for r in map(json.loads,path.read_text().splitlines())} if path.exists() else set()
    with path.open('a') as out:
        for i,row in enumerate(rows):
            if i in done:continue
            res=analyze(list(map(P,row['residual'])),edges[i],fam)
            print(i,res,flush=True);out.write(json.dumps(dict(id=i,**res),separators=(',',':'))+'\n');out.flush()
if __name__=='__main__':run(int(sys.argv[1]))

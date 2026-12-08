"""Restore the radial variable on surviving exceptional coefficient-field pieces."""
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import json,sys
from flint import fmpq_poly
path=Path(__file__).with_name('circle-host-exact-phase-pairs.py');sp=spec_from_file_location('ph',path);ph=module_from_spec(sp);sp.loader.exec_module(ph)
def radial(p,q,lam,piece,word):
    F,P,Q=ph.field(tuple(p),tuple(q),lam,tuple(map(int,piece)));one=ph.one;zero=ph.zero
    red=lambda a:a%F
    inv=lambda a:a.xgcd(F)[1]%F
    def poly(*args):
        v=[red(a) for a in args]
        while v and not v[-1]:v.pop()
        return v
    def add(u,v):return poly(*[(u[i] if i<len(u) else zero)+(v[i] if i<len(v) else zero) for i in range(max(len(u),len(v)))])
    def scl(v,a):return poly(*[x*a for x in v])
    def sub(u,v):return add(u,scl(v,-one))
    def mul(u,v):
        w=[zero]*(len(u)+len(v))
        for i,a in enumerate(u):
            for j,b in enumerate(v):w[i+j]=w[i+j]+a*b
        return poly(*w)
    def divrem(u,v):
        if not v:raise ZeroDivisionError
        quo=[];u=u.copy();vi=inv(v[-1])
        while len(u)>=len(v):
            j=len(u)-len(v);a=red(u[-1]*vi);quo=add(quo,[zero]*j+[a]);u=sub(u,[zero]*j+scl(v,a))
        return quo,u
    def gcd(u,v):
        while v:u,v=v,divrem(u,v)[1]
        return scl(u,inv(u[-1])) if u else []
    _,mode,h,c,d=word;assert mode<2
    A=[P,inv(P),Q,inv(Q)];B=[A[1],A[0],A[3],A[2]];Z=A[0]+A[2];Y=B[0]+B[2];b=red(Z*Y);S=[red(Z*e+Y*a) for a,e in zip(A,B)]
    fixed=[red((A[i]-A[j])*(B[i]-B[j])) for i,j in [(0,1),(2,3),(0,3),(0,2)]]
    i,j,l=(1,0,3) if mode else (0,1,3);H=fixed[h];k=red(B[c]*A[d]-B[d]*A[c]);assert k
    t=poly(zero,one);J=poly((2-H)*(A[d]-A[c]),(S[j]-S[i])*A[d]-(S[l]-S[i])*A[c]);I=poly((2-H)*(B[c]-B[d]),B[c]*(S[l]-S[i])-B[d]*(S[j]-S[i]))
    N=poly(1-H,-S[i],b);U=sub(mul(J,I),poly(k*k));off=poly(-one,zero,b)
    palette=[poly(k*v) for v in fixed]+[sub(poly(2*k),add(scl(J,e),scl(I,a))) for a,e in zip(A,B)]
    V=sub(poly(k*H,k*S[i]),mul(t,add(scl(I,Z),scl(J,Y))))
    guards=[t,off,*palette]+[sub(a,w) for i,a in enumerate(palette) for w in palette[:i]]
    surviving=[]
    for num,hue in enumerate(palette):
        G=gcd(gcd(N,U),sub(V,hue))
        for e in guards:
            while len(G)>1:
                D=gcd(G,e)
                if len(D)<=1:break
                G,rem=divrem(G,D);assert not rem
        if len(G)>1:
            surviving.append({'label':num,'poly':[[str(c) for c in a.coeffs()] for a in G]})
    return surviving

if __name__=='__main__':
    root=Path(sys.argv[1]);xs=json.loads((root/'pair-grades/exact-pairs.json').read_text());P=json.loads((root/'native-physical/supports.json').read_text())['supports'];Q=json.loads((root/'reverse/supports.json').read_text())['supports'];out=[]
    for row in xs:
        k,i,id,j,l,s=row['binding']
        for e in row['pieces']:
            if e['witness'][0]!='survives':continue
            z=radial(P[k]['poly'],Q[j]['poly'],row['separatingWeight'],e['factor'],ph.source(id)['word'])
            out.append({'binding':row['binding'],'fifthLabels':z})
    Path(sys.argv[2]).write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(len(out),sum(bool(t['fifthLabels']) for t in out))

"""Grade every isolated seven-hue marker in its own algebraic coordinate field."""
import json,runpy,sys
from itertools import combinations,product
from pathlib import Path
from flint import fmpq_poly as Q,fmpz_poly as ZP,nmod_poly,fmpz,acb,ctx
P=Path(__file__).resolve().parent;E=runpy.run_path(str(P/'exact.py'))
models=E['B']['W']['MODELS'];one=Q([1]);zero=Q([])
triples=list(combinations(range(6),3));pairs=list(combinations(range(6),2))
def matrix(S):
    return {(i,j,k):(S[j][0]-S[i][0],S[j][1]-S[i][1],S[k][0]-S[i][0],S[k][1]-S[i][1]) for i,j,k in triples}
def setup(m,name,J,x,w):
    n=models[m]['torsion'];mul=lambda a,b:(a*b)%J
    def div(a,b):
        g,v,_=b.xgcd(J);assert g==1
        return mul(a,v)
    S=[(zero,zero)]+[(w**(j%n)%J,w**((-j)%n)%J) for _,j in models[m]['pins']]
    distance=lambda a,b:mul(a[0]-b[0],a[1]-b[1])
    old=[]
    for i,j in combinations(range(5),2):
        h=distance(S[i],S[j])
        if h not in old:old.append(h)
    assert len(old)==3
    k,aa,bb=name.split('-');i,j=int(aa),int(bb);u,v=S[i]
    if k=='circle':
        if x==u:return None
        y=v+div(old[j],x-u)
    else:
        a,b=S[j];y=div(mul(a,b)-mul(u,v)-mul(b-v,x),a-u)
    S.append((x,y))
    H=[]
    for i,j in pairs:
        h=distance(S[i],S[j])
        if h not in H:H.append(h)
    if len(H)!=7 or any(not h for h in H):return None
    D={tr:mul(a,d)-mul(b,c) for tr,(a,b,c,d) in matrix(S).items()}
    for Q4 in combinations(range(6),4):
        if not any(D[t] for t in combinations(Q4,3)):return None
    N=[mul(a,b) for a,b in S]
    for Q5 in combinations(range(6),5):
        tr=next(t for t in combinations(Q5,3) if D[t]);i,j,k=tr
        a,b,c,d=matrix(S)[tr]
        A=mul(N[j]-N[i],d)-mul(N[k]-N[i],b);B=mul(a,N[k]-N[i])-mul(c,N[j]-N[i])
        if all(mul(D[tr],N[z]-N[i])==mul(A,S[z][0]-S[i][0])+mul(B,S[z][1]-S[i][1]) for z in Q5):return None
    return S,H,D
def finite(S,H,p):
    norm=lambda a:a[0]*a[1]%p
    dist=lambda a,b:(a[0]-b[0])*(a[1]-b[1])%p
    NN=list(map(norm,S));Hset=set(H);tri={};pool=set()
    old={dist(S[i],S[j]) for i,j in combinations(range(5),2)}
    def accept(t):
        if t in S:return
        spokes=[dist(t,s) for s in S]
        if len(set(spokes[:5])-old)==5:return
        if len(Hset|set(spokes))<=8:pool.add(t)
    for tr in triples:
        i,j,k=tr
        a,b=(S[j][1]-S[i][1])%p,(S[j][0]-S[i][0])%p
        c,d=(S[k][1]-S[i][1])%p,(S[k][0]-S[i][0])%p
        e=(a*d-b*c)%p
        if not e:continue
        inv=pow(e,-1,p);A,B,C,D=(t*inv%p for t in (d,-b,-c,a));f=NN[j]-NN[i];g=NN[k]-NN[i]
        tri[tr]=A,B,C,D,f,g
        accept(((A*f+B*g)%p,(C*f+D*g)%p))
    active=set(combinations(range(6),4))
    while active:
        tr=max(tri,key=lambda t:sum(set(t)<=set(s) for s in active))
        targets={s for s in active if set(tr)<=set(s)};assert targets
        active-=targets
        A,B,C,D,f,g=tri[tr];i,j,k=tr
        for u,v,z in product(H,repeat=3):
            r,s=f+u-v,g+u-z;pos=((A*r+B*s)%p,(C*r+D*s)%p)
            if dist(pos,S[i])==u:accept(pos)
    bank=sorted(pool);rays=[{dist(t,s) for s in S}-Hset for t in bank]
    ed=[[dist(a,b) for b in bank[:i]] for i,a in enumerate(bank)]
    best=0
    def visit(sel,tail,pal):
        nonlocal best
        best=max(best,len(sel))
        for z,j in enumerate(tail):
            if len(sel)+len(tail)-z<=best:break
            new=pal|rays[j]|({ed[j][i] for i in sel}-Hset)
            if len(new)<=1:visit(sel+[j],[q for q in tail[z+1:] if len(new|rays[q]|({ed[q][j]}-Hset))<=1],new)
    visit([],list(range(len(bank))),set())
    return len(bank),6+best
def physical_marker_possible(m,name,h):
    """Every embedding of the pin phase is included, and root isolations
    exclude only the nonzero residuals of the real line/circle equation."""
    ctx.prec=128;n=models[m]['torsion'];jj=models[m]['pins'];roots=ZP(list(h)).complex_roots()
    from math import gcd
    from flint import arb
    kind,aa,bb=name.split('-');i,j=int(aa),int(bb)
    for t in range(1,n):
        if gcd(t,n)!=1:continue
        angle=arb(2*t)/n;w=acb(angle.cos_pi(),angle.sin_pi());S=[acb(0)]+[w**(k%n) for _,k in jj]
        old=[];labs=[]
        # Determine the canonical three old indices combinatorially in the
        # cyclotomic field rather than trying to identify overlapping balls.
        ph=Q(ZP.cyclotomic(n));W=Q([0,1]);A=[zero]+[(W**(k%n))%ph for _,k in jj]
        V=[zero]+[(W**((-k)%n))%ph for _,k in jj]
        for v,z in combinations(range(5),2):
            d=((A[v]-A[z])*(V[v]-V[z]))%ph
            if d not in labs:labs.append(d);old.append((S[v]-S[z])*(S[v]-S[z]).conjugate())
        assert len(labs)==3
        for x,_ in roots:
            dx=x-S[i]
            if kind=='circle':test=dx*dx.conjugate()-old[j]
            else:
                dy=x-S[j];test=dx*dx.conjugate()-dy*dy.conjugate()
            if test.contains(0):return True
    return False

def grade(m,name,h):
    if ZP(list(h)).is_cyclotomic():return {'h':h,'reason':'fifth rim vertex','upper':0}
    if not physical_marker_possible(m,name,h):return {'h':h,'reason':'no physical chart root','upper':0}
    N=models[m]['torsion'];phase=tuple(map(int,ZP.cyclotomic(N)));l,sections=E['primitive'](tuple(h),phase);records=[]
    for part in sections:
        J,x,w=E['physical_field'](tuple(h),phase,l,part);B=setup(m,name,J,x,w)
        rec={'part':part}
        if B is None:rec.update(upper=0,reason='degenerate flags');records.append(rec);continue
        S,H,D=B
        # Equality of the two split coordinates under complex conjugation is
        # necessary in some complex embedding. Disjoint Arb balls exclude all.
        ctx.prec=160
        def val(poly,root):
            out=acb(0)
            for c in reversed(poly.coeffs()):out=out*root+acb(c)
            return out
        physical=False
        for root,n0 in ZP(list(part)).complex_roots():
            xx,yy=S[-1]
            if (val(xx,root).conjugate()-val(yy,root)).contains(0):
                physical=True;break
        if not physical:rec.update(upper=0,reason='no physical signed embedding');records.append(rec);continue
        attempts=0;best=1000000
        for p in range(10007,180001):
            if (p-1)%N or not fmpz(p).is_prime() or part[-1]%p==0:continue
            for root,e in nmod_poly(list(part),p).roots():
                r=int(root)
                def ev(a):
                    y=0
                    for c in reversed(a.coeffs()):y=(y*r+int(c.p)*pow(int(c.q),-1,p))%p
                    return y
                try:
                    S0=[tuple(map(ev,s)) for s in S];H0=list(map(ev,H))
                    if len(set(H0))!=7 or 0 in H0 or any(d and not ev(d) for d in D.values()):continue
                except ValueError:continue
                cnt,cap=finite(S0,H0,p);attempts+=1
                if cap<best:rec.update(upper=cap,prime=p,theta=r,bank=cnt);best=cap
                if best<17 or attempts>=3:break
            if best<17 or attempts>=3:break
        assert attempts;records.append(rec)
    return dict(h=h,primitiveLambda=l,fields=records,upper=max(r['upper'] for r in records))
if __name__=='__main__':
    m=int(sys.argv[1]);c=sys.argv[2];start,end=map(int,sys.argv[3:5]);Z=json.loads((P/f'seven-{m}-{c}.json').read_text())
    pol=Z['polynomials'];end=min(end,len(pol));rows=[grade(m,c,h) for h in pol[start:end]];f=P/f'seven-physical-{m}-{c}-{start:04}.json'
    f.write_text(json.dumps(dict(model=m,chart=c,start=start,end=end,rows=rows),separators=(',',':'))+'\n')
    print(m,c,start,end,sum(r['upper']>=17 for r in rows),flush=True)

"""Exact remaining cubic systems for three nested congruent isosceles triangles."""
from nine_isosceles_pairs import *
import sys

def transpose(w):return [w[3*j+i] for i in range(3) for j in range(3)]
def trilaterate(w,v):
    s,r=rowcol(w,v)
    d=s[1]-s[0];t=r[1]-r[0];h=2*r[2]-r[0]-r[1];l=2*s[2]-s[0]-s[1]+t
    return s,r,d,t,h,l
def one(ab,ac,bc,v):
    a,b,c=[trilaterate(w,v) for w in (ab,ac,bc)]
    s,r,d,t,h,l=a;fs=[g[5] for g in (a,b,c)]
    for _,_,d2,t2,h2,_ in (b,c):
        fs.extend([h*d2-h2*d,h*(d*d-d2*d2)+d*(t*t-t2*t2)])
    seen={}
    for i,j in product(range(3),repeat=2):
        k=bc[3*i+j]
        f=h*(s[i]-b[0][j])**2+d*(r[i]-b[1][j])**2
        if k in seen:fs.append(f-seen[k])
        else:seen[k]=f
    return fs
def geom(word,x,y):
    ab,ac,bc=word
    v=[F(0),F(1),x,y]
    if len(set(v))<4:return []
    s,r,d,t,n,_=trilaterate(ab,v)
    if not d or not n:return []
    h=n/d;heights=rts(h/3)
    if not heights or h==3:return []
    ht=max(heights);A=[(F(-1),F()),(F(1),F()),(F(),ht)]
    distance=lambda p,q:(p[0]-q[0])**2+3*(p[1]-q[1])**2
    res=[]
    for scale in rts(64/(d*d+t*t/h)):
        def points(mat):
            s,r,*_=trilaterate(mat,v)
            return [(scale*x/4,(scale*y+2*h-2)/(12*ht)) for x,y in zip(s,r)]
        B=points(ab);C=points(ac);sites=A+B+C
        if not validconv(sites):continue
        M={};ok=True
        for P,Q,w in ((A,B,ab),(A,C,ac),(B,C,bc)):
            for i,j in product(range(3),repeat=2):
                k=w[3*i+j];val=distance(P[i],Q[j]);ok&=M.setdefault(k,val)==val
        if not ok or len(set(M.values()))<4:continue
        if not all([distance(T[i],T[j]) for i,j in combinations(range(3),2)]==[4,1+h,1+h] for T in [B,C]):continue
        if len({v3(z) for z in M.values()})!=1 or max(v3(z) for z in M.values())>=min(v3(4),v3(1+h)):continue
        res.append([[str(x),str(y)] for x,y in sites])
    return res
def solve(line):
    w=list(map(int,line.strip()));ab,ac,bc=[w[i:i+9] for i in (0,9,18)];v=[R.zero,R.one,X,Y]
    fs=[];den=[]
    for a,b,c in ((ab,ac,bc),(transpose(ab),bc,ac),(transpose(ac),transpose(bc),ab)):
        pp=build(a,v)
        if pp is None:return {'unit':True}
        den.extend(pp[1]);fs.extend(pp[0]);fs.extend(one(a,b,c,v))
    ff={}
    for f in sorted((f for f in fs if f),key=lambda v:len(v)):
        z=normalize(f,den)
        if z.is_ground:return {'unit':True}
        ff[str(z)]=z.as_expr()
    x,y=S.symbols('x y')
    G=S.groebner(list(ff.values()),x,y,order='lex',domain=S.QQ)
    exprs=[p.as_expr() for p in G.polys]
    if S.Integer(1) in exprs:return {'unit':True}
    if not G.is_zero_dimensional:return {'open':list(map(str,exprs))}
    uy=[g for g in exprs if not g.has(x)]
    assert uy
    out=[]
    for y0 in S.Poly(uy[0],y).ground_roots():
        univ=[S.Poly(g.subs({y:y0}),x) for g in exprs]
        univ=[p for p in univ if not p.is_zero]
        assert univ
        for x0 in univ[0].ground_roots():
            if any(p.eval(x0)!=0 for p in univ):continue
            if len({F(0),F(1),F(x0),F(y0)})==4:
                out.append({'ratios':[str(x0),str(y0)],'sites':geom((ab,ac,bc),F(x0),F(y0))})
    return {'finite':out,'basis':list(map(str,exprs))}
if __name__=='__main__':
    for s in open(sys.argv[1]):
        print(json.dumps({'word':s.strip(),**solve(s)},sort_keys=True),flush=True)

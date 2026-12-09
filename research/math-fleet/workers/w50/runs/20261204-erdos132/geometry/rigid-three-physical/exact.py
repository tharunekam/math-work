"""Exact real/split-coordinate grading of the remaining rigid marker embeddings."""
import json,runpy,sys,math
from pathlib import Path
from functools import cache
from flint import fmpz_poly,fmpq_poly,fmpz_mpoly_ctx,acb,arb,ctx
P=Path(__file__).resolve().parent;B=runpy.run_path(str(P/'physical.py'));Q=fmpq_poly
O=Q([1]);Z=Q([]);T=Q([0,1])
M=fmpz_mpoly_ctx.get(('s','q'));S,V=M.gens()
def ev(poly,x,J):
    out=Z
    for c in reversed(poly.coeffs()):out=(out*x+c)%J
    return out
def ball_eval(coeff,x):
    v=acb(0)
    for t in reversed(coeff):v=v*x+t
    return v
@cache
def primitive(p,q):
    A=fmpz_poly(list(p));Q0=fmpz_poly(list(q))
    def mp(a,t):
        v=M.constant(0)
        for c in reversed(a.coeffs()):v=v*t+int(c)
        return v
    b=mp(Q0,V)
    for l in range(1,300):
        h=mp(A,S-l*V).resultant(b,'q')
        h=fmpz_poly([h.to_dict().get((i,0),0) for i in range(1+h.degrees()[0])])
        assert h.degree()==A.degree()*Q0.degree()
        if h.gcd(h.derivative()).degree()==0:
            return l,[tuple(map(int,f.coeffs())) for f,e in h.factor()[1]]
    raise ArithmeticError('no primitive separating coordinate')
@cache
def physical_field(p,q,l,part):
    A,B=Q(list(p)),Q(list(q));J=Q(list(part));a=[];g=A
    for i in range(A.degree()+1):
        a.append((g*((-l)**i)/math.factorial(i))%J);g=g.derivative()
    b=[Q([c]) for c in B.coeffs()]
    def trim(v):
        while v and not v[-1]:v.pop()
        return v
    while b:
        common,inv,_=b[-1].xgcd(J);assert common==1
        b=[(t*inv)%J for t in b];r=a.copy()
        while len(r)>=len(b):
            n=len(r)-len(b);c=r[-1]
            for i,j in enumerate(b):r[n+i]=(r[n+i]-c*j)%J
            trim(r)
        a,b=b,r
    assert len(a)==2 and a[1]==1
    y=(-a[0])%J;x=(T-l*y)%J
    assert not ev(A,x,J) and not ev(B,y,J)
    return J,x,y
def boundfields(p,q,x,y):
    l,parts=primitive(p,q);ball=x+l*y
    chosen=[f for f in parts if ball_eval(f,ball).contains(0)]
    assert chosen
    for f in chosen:yield {'lambda':l,'factor':list(map(str,f))},physical_field(p,q,l,f),ball
def grade_field(m,wordrows,ids,J,x,y,w):
    h=B['W']['MODELS'][m]['torsion'];MUL=lambda a,b:(a*b)%J
    pin=[(Z,Z)]+[(w**(j%h)%J,w**((-j)%h)%J) for _,j in B['W']['MODELS'][m]['pins']]
    def dist(a,b):return MUL(a[0]-b[0],a[1]-b[1])
    H=[]
    for i,pt in enumerate(pin):
        for j in range(i+1,len(pin)):
            c=dist(pt,pin[j])
            if c not in H:H.append(c)
    assert len(H)==3
    H+= [dist((x,y),p) for p in pin]
    if any(not a for a in H) or len({str(a) for a in H})<8:return {'inadmissible':True,'upper':0}
    (u,v),(s,t)=pin[1:3];D=MUL(v,s)-MUL(u,t);g,iv,_=D.xgcd(J);assert g==1
    sites=[];passids=[]
    for i in ids:
        a,b,c=wordrows[i]['word'];f=H[a]-H[b]+O;g=H[a]-H[c]+O
        point=MUL(MUL(s,f)-MUL(u,g),iv),MUL(MUL(v,g)-MUL(t,f),iv)
        if dist(point,pin[0])!=H[a] or any(dist(point,q) not in H for q in [pin[3],pin[4],(x,y)]):continue
        assert dist(point,pin[1])==H[b] and dist(point,pin[2])==H[c]
        assert point not in sites
        sites.append(point);passids.append(i)
    adj=[{j for j,z in enumerate(sites) if j!=i and dist(a,z) in H} for i,a in enumerate(sites)]
    def clique(allowed):
        best=[]
        def walk(sel,tail):
            nonlocal best
            if len(sel)>len(best):best=sel
            for j,i in enumerate(tail):
                if len(sel)+len(tail)-j<=len(best):return
                if allowed(sel+[i]):walk(sel+[i],[v for v in tail[j+1:] if v in adj[i]])
        walk([],list(range(len(sites))));return best
    best=clique(lambda s:True);raw=6+len(best)
    if raw>=17:
        from itertools import combinations
        pts=pin+[(x,y)]+sites
        norm=[MUL(a,b) for a,b in pts]
        cross=lambda a,b:MUL(a[0],b[1])-MUL(a[1],b[0])
        limits=set()
        for i in range(len(pts)):
            vec=[(a-pts[i][0],b-pts[i][1],norm[j]-norm[i]) for j,(a,b) in enumerate(pts)]
            for j in range(i):
                line=tuple(n for n,c in enumerate(vec) if not cross(vec[j],c))
                if len(line)>=4:limits.add((4,line))
                for k in range(j):
                    a,b=vec[j],vec[k];ab=cross(a,b)
                    if not ab:continue
                    ids=tuple(n for n,c in enumerate(vec) if not(MUL(ab,c[2])+MUL(cross(b,c),a[2])+MUL(cross(c,a),b[2])))
                    if len(ids)>=5:limits.add((5,ids))
        def allowed(s):
            chosen=set(range(6))|{6+i for i in s}
            return all(len(chosen.intersection(pts))<k for k,pts in limits)
        if not allowed([]):return {'inadmissible':False,'fixedGeneralPosition':False,'paletteUpper':raw,'upper':0}
        best=clique(allowed)
    return {'inadmissible':False,'passingWords':passids,'cliqueWitness':[passids[i] for i in best],'paletteUpper':raw,'upper':6+len(best)}
def run(m,rows,case,branch):
    h=tuple(map(int,case['h']));N=B['W']['MODELS'][m]['torsion'];k=branch['pinPower'];ctx.prec=case['bits']
    H=fmpz_poly(list(h));root=H.complex_roots()[branch['root']][0]
    # Every root of a cyclotomic polynomial is already at distance one from the pinned center.
    if H.is_cyclotomic():return {'onUnitCircle':True,'upper':0}
    V=arb(2*k)/N;wball=acb(V.cos_pi(),V.sin_pi());subs=[]
    for cert,(J,x,w),sball in boundfields(h,tuple(map(int,fmpz_poly.cyclotomic(N).coeffs())),root,wball):
        if root.imag.is_zero(): ys=[([],J,x,x,w)]
        elif len(h)==3:ys=[([],J,x,-Q([h[1]])/h[2]-x,w)]
        else:
            ys=[]
            for c,(H2,s,y),_ in boundfields(tuple(map(int,cert['factor'])),h,sball,root.conjugate()):
                ys.append(([c],H2,ev(x,s,H2),y,ev(w,s,H2)))
        for rest,H2,x2,y2,w2 in ys:
            out=grade_field(m,rows,branch['possible'],H2,x2,y2,w2)
            subs.append({'primitive':[cert]+rest,**out})
    return {'fields':subs,'upper':max(z['upper'] for z in subs)}
if __name__=='__main__':
    m=int(sys.argv[1]);rows=B['rows'](m);out=[]
    coordinates=P/f'coordinates-{m}.json'
    if m in [8,9] and not coordinates.exists():
        print(m,'covered by the complete frame-7 primitive embeddings')
        raise SystemExit(0)
    target=json.loads(coordinates.read_text())
    assert not target['genericOpen']
    packets=[json.loads(f.read_text()) for f in sorted(P.glob(f'physical-{m}-*.json'))]
    assert [c['h'] for b in packets for c in b['rows']]==target['support']
    for b in packets:
        for c in b['rows']:
            for p in c['tails']:out.append({'h':c['h'],'root':p['root'],'pinPower':p['pinPower'],**run(m,rows,c,p)})
    dst=P/f'exact-{m}.json';dst.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(m,len(out),max([v['upper'] for v in out],default=0))

"""Faithfully reduce the finite fixed-site bank when each observer adds at most three pin colors."""
from collections import Counter
from itertools import combinations,product
from math import gcd,lcm
from pathlib import Path
from functools import cache
import json,runpy,sys
from flint import fmpq_poly as Q,fmpz_poly as ZP,fmpz_mpoly_ctx,nmod_poly,fmpz
P=Path(__file__).resolve().parent
MODELS=json.loads((P.parent/'center-four-rim/low-angular-models.json').read_text())[:10]
Residue=runpy.run_path(str(P.parent/'five-intermediate-chords/weak-old-fibers.py'))['Residue']
C=fmpz_mpoly_ctx.get(('x','w'));X,W=C.gens()
def build(m):
    row=MODELS[m];h=row['torsion'];phi=Q(ZP.cyclotomic(h));w=Q([0,1]);one=Q([1]);zero=Q([])
    mul=lambda a,b:(a*b)%phi
    def div(a,b):
        g,s,_=b.xgcd(phi);assert g==1
        return mul(a,s)
    pins=[(zero,zero)]+[(w**(t%h)%phi,w**((-t)%h)%phi) for _,t in row['pins']]
    def dist(a,b):return mul(a[0]-b[0],a[1]-b[1])
    old=[]
    for a,b in combinations(pins,2):
        d=dist(a,b)
        if d not in old:old.append(d)
    assert len(old)==3
    def line(i,j,t):
        (x,y),(u,v)=pins[i],pins[j];a=v-y;b=u-x
        return div(b,a),div(mul(u,v)-mul(x,y)+t,a)
    axes={};circles=[];rational=list(pins)
    for i,j in combinations(range(5),2):
        a,b=line(i,j,zero);key=(str(a),str(b));axes.setdefault(key,{'value':(a,b),'pairs':[]})['pairs'].append((i,j))
        for d,e in product(old,repeat=2):circles.append((i,d,line(i,j,d-e)))
    for ax in axes.values():
        for i,d in product(range(5),old):circles.append((i,d,ax['value']))
    for u,v in combinations(axes.values(),2):
        b,c=u['value'];d,e=v['value']
        if b==d:continue
        y=div(c-e,b-d);x=c-mul(b,y);rational.append((x,y))
    weak=[]
    for ax in axes.values():
        if len(ax['pairs'])<2:continue
        b,c=ax['value'];on=[i for i,(x,y) in enumerate(pins) if x+mul(b,y)==c]
        weak.append({'line':(b,c),'pairs':ax['pairs'],'pins':on})
    # Each circle/line intersection and rational intersection gives both coordinate equations.
    equations=[];tag=lambda a:tuple(str(x) for x in a)
    def addpoly(c):
        lead=c[-1];v=tuple(div(a,lead) for a in c);equations.append(v)
    for u,v in rational:
        addpoly([-u,one]);addpoly([-v,one])
    for i,r,(b,c) in circles:
        u,v=pins[i]
        addpoly([mul(u,mul(b,v)-c)-mul(b,r),c-mul(b,v)+u,-one])
        addpoly([mul(v,u-c)-r,c-u+mul(b,v),-b])
    data={tag(f):f for f in equations};base=C.from_dict({(0,k):int(a) for k,a in enumerate(ZP.cyclotomic(h)) if a})
    factors=set()
    for f in data.values():
        den=1
        for a in f:
            for c in a:den=lcm(den,int(c.q))
        zp=C.from_dict({(i,k):int(v*den) for i,a in enumerate(f) for k,v in enumerate(a) if v})
        r=zp.resultant(base,'w');d=r.to_dict();norm=ZP([d.get((i,0),0) for i in range(1+r.degrees()[0])])
        assert norm
        factors.update(tuple(map(int,j.coeffs())) for j,e in norm.factor()[1])
    return pins,old,circles,rational,weak,sorted(factors,key=lambda h:(len(h),h))
def grade(m,data,p):
    pins,old,circles,rational,weak,factors=data
    n=MODELS[m]['torsion']
    if (p-1)%n or not fmpz(p).is_prime():return None
    prod=nmod_poly([1],p)
    for f in factors:
        g=nmod_poly(list(f),p)
        if g.degree()!=len(f)-1 or g.gcd(g.derivative()).degree() or g.gcd(prod).degree():return None
        prod*=g
    w=next(r for r in (pow(x,(p-1)//n,p) for x in range(1,p)) if all(pow(r,j,p)!=1 for j in range(1,n)))
    def ev(a):
        o=0
        for c in reversed(a.coeffs()):o=(o*w+int(c.p)*pow(int(c.q),-1,p))%p
        return o
    K=Residue(p);S=[tuple(map(ev,a)) for a in pins];H={ev(t) for t in old}
    assert len(set(S))==5 and len(H)==3 and 0 not in H
    dist=lambda s,t:K.mul(K.sub(s[0],t[0]),K.sub(s[1],t[1]))
    pool={tuple(map(ev,x)) for x in rational}
    for i,t,(b,c) in circles:
        b,c,v=ev(b),ev(c),ev(t);x,y=S[i]
        assert b
        for z in K.roots(p-1,(c-b*y+x)%p,(x*(b*y-c)-b*v)%p):
            pool.add((z,K.scale(K.sub(c,z),pow(b,-1,p))))
    bank=sorted(q for q in pool if q not in S and len(H|{dist(q,s) for s in S})<=6)
    # A board with at most eight colors has at most five additional colors at all finite sites jointly.
    rays=[{dist(q,s) for s in S}-H for q in bank]
    edge=[[dist(a,b) for b in bank[:i]] for i,a in enumerate(bank)]
    best=[];nodes=0
    def search(sel,tails,colors):
        nonlocal best,nodes
        nodes+=1
        if len(sel)>len(best):best=sel
        for i,j in enumerate(tails):
            if len(sel)+len(tails)-i<=len(best):return
            fresh=colors|rays[j]|({edge[j][k] for k in sel}-H)
            if len(fresh)>5:continue
            nxt=[v for v in tails[i+1:] if len(fresh|rays[v]|({edge[v][j]}-H))<=5]
            search(sel+[j],nxt,fresh)
    search([],list(range(len(bank))),set())
    return {'model':m,'prime':p,'phase':w,'coordinateFactors':factors,'squarefreeDegree':int(prod.degree()),
            'fixedRecordCount':len(pool),'eligibleFiniteSites':len(bank),'nodes':nodes,'finiteMaximum':5+len(best),
            'weak':[{'pairs':a['pairs'],'pins':a['pins']} for a in weak],
            'orderBound':5+len(best)+sum(3-len(a['pins']) for a in weak)}
if __name__=='__main__':
    m=int(sys.argv[1]);data=build(m);n=MODELS[m]['torsion']
    for t in range(10000,30000):
        p=n*t+1
        try:z=grade(m,data,p)
        except ValueError:continue
        if z is not None:break
    else:raise ArithmeticError('no faithful split prime')
    f=P/f'fixed-bank-{m}.json';f.write_text(json.dumps(z,separators=(',',':'))+'\n')
    print(m,z['prime'],z['finiteMaximum'],z['weak'],z['orderBound'])

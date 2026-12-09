"""Use exact incidence with lines/circles through the fixed pins before adding weak-line seats."""
import json,runpy,sys
from itertools import combinations
from pathlib import Path
from flint import fmpq_poly as Q,fmpz_poly as ZP
P=Path(__file__).resolve().parent
base=runpy.run_path(str(P/'fixed-bank.py'))
models=base['MODELS'];Residue=base['Residue']

def members(model,data,p,w):
    pins,old,charts,points,weak,factors=data
    phi=Q(ZP.cyclotomic(models[model]['torsion']));one=Q([1]);zero=Q([])
    mul=lambda a,b:(a*b)%phi
    def div(a,b):
        d,s,_=b.xgcd(phi);assert d==1
        return mul(a,s)
    def ev(a):
        r=0
        for z in reversed(a.coeffs()):r=(r*w+int(z.p)*pow(int(z.q),-1,p))%p
        return r
    R=Residue(p); geoms={};weakIDs=[]
    def incidence(g,t):
        k,l,m,s=g;x,y=t;return mul(k,mul(x,y))+mul(l,x)+mul(m,y)+s
    def geom(g,cap):
        lead=next(t for t in g if t);g=tuple(div(t,lead) for t in g)
        key=tuple(map(str,g))
        if key not in geoms:geoms[key]={'g':g,'cap':cap,'pins':sum(not incidence(g,t) for t in pins),'roots':set()}
        return key
    for a,b in combinations(pins,2):
        x,y=a;u,v=b
        geom((zero,v-y,x-u,mul(y,u)-mul(x,v)),3)
    for a,b,c in combinations(pins,3):
        x,y=a;u,v=b;s,t=c
        d=mul(u-x,t-y)-mul(s-x,v-y)
        if not d:continue
        h=mul(u,v)-mul(x,y);g=mul(s,t)-mul(x,y)
        l=div(mul(h,t-y)-mul(g,v-y),d);m=div(mul(u-x,g)-mul(s-x,h),d)
        geom((one,-l,-m,mul(l,x)+mul(m,y)-mul(x,y)),4)
    for a in weak:
        b,c=a['line'];weakIDs.append(geom((zero,one,b,-c),3))
    pool=set()
    for a in points:
        t=tuple(map(ev,a));pool.add(t)
        for G in geoms.values():
            if not incidence(G['g'],a):G['roots'].add(t)
    for i,r,(b,c) in charts:
        u,v=pins[i];B=ev(b);C=ev(c);inv=pow(B,-1,p)
        A=c-mul(b,v)+u;F=mul(u,mul(b,v)-c)-mul(b,r)
        lift=lambda x:(x,R.scale(R.sub(C,x),inv))
        pts={lift(x) for x in R.roots(p-1,ev(A),ev(F))};pool.update(pts)
        for G in geoms.values():
            k,l,m,s=G['g'];a=mul(k,c)+mul(l,b)-m-mul(k,A);f=mul(m,c)+mul(b,s)-mul(k,F)
            if not a:
                if not f:G['roots'].update(pts)
            else:
                x=div(-f,a)
                if not (mul(x,A-x)+F):
                    t=lift(ev(x));assert t in pts;G['roots'].add(t)
    return R,pool,[tuple(map(ev,a)) for a in pins],{ev(h) for h in old},geoms,weakIDs

def grade(m):
    prior=json.loads((P/f'fixed-bank-{m}.json').read_text());p,w=prior['prime'],prior['phase']
    data=base['build'](m)
    R,pool,S,H,geoms,weak=members(m,data,p,w)
    dist=lambda a,b:R.mul(R.sub(a[0],b[0]),R.sub(a[1],b[1]))
    bank=sorted(t for t in pool if t not in S and len(H|{dist(t,s) for s in S})<=6)
    assert len(bank)==prior['eligibleFiniteSites']
    rays=[{dist(t,s) for s in S}-H for t in bank]
    ed=[[dist(a,b) for b in bank[:i]] for i,a in enumerate(bank)]
    G=list(geoms);cap=[geoms[k]['cap']-geoms[k]['pins'] for k in G];wi=[G.index(k) for k in weak]
    groups=[[j for j,k in enumerate(G) if t in geoms[k]['roots']] for t in bank]
    out={}
    for limit in (2,3):
        maximum=0;finite=0;nodes=0;best=None
        def rec(sel,left,colors,caps):
            nonlocal maximum,finite,nodes,best
            nodes+=1;finite=max(finite,5+len(sel))
            openSeats=sum(caps[j] for j in wi) if limit==3 else 0
            value=5+len(sel)+openSeats
            if value>maximum:maximum=value;best=(sel.copy(),openSeats)
            for t,j in enumerate(left):
                # Cap the total and recorded finite maximum simultaneously.
                if 5+len(sel)+len(left)-t<=finite and value+len(left)-t<=maximum:return
                if any(caps[g]<=0 for g in groups[j]):continue
                new=colors|rays[j]|({ed[j][i] for i in sel}-H)
                if len(new)>5:continue
                cc=caps.copy()
                for g in groups[j]:cc[g]-=1
                tail=[k for k in left[t+1:] if len(new|rays[k]|({ed[k][j]}-H))<=5]
                rec(sel+[j],tail,new,cc)
        rec([],[i for i,r in enumerate(rays) if len(r)<=limit],set(),cap)
        out[limit]=dict(finiteMaximum=finite,orderBound=maximum,nodes=nodes,witness=best)
    return dict(model=m,prime=p,phase=w,incidences=[dict(equation=k,cap=geoms[k]['cap'],pins=geoms[k]['pins'],bank=len(geoms[k]['roots'])) for k in G],weak=wi,grades=out)
if __name__=='__main__':
    m=int(sys.argv[1]);prior=json.loads((P/f'fixed-bank-{m}.json').read_text())
    if prior['orderBound']<17 and '--full' not in sys.argv:
        z={'model':m,'method':'finite-bank bound sufficient','prime':prior['prime'],'phase':prior['phase'],
           'grades':{'2':{'orderBound':prior['finiteMaximum']},'3':{'orderBound':prior['orderBound']}}}
    else:
        z=grade(m)
    (P/f'incidence-bank-{m}.json').write_text(json.dumps(z,separators=(',',':'))+'\n')
    print(m,[(t,r['orderBound']) for t,r in z['grades'].items()],flush=True)

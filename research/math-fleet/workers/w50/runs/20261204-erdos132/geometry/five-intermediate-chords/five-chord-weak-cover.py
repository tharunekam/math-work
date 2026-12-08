"""Cover five-chord boards having no calibrated three-fresh-spoke observer.

A site is either on a pin bisector with at most three projection levels, has
three old spokes, or lies on a bisector with two distinct old spoke values.
The latter two alternatives give a rational point and one univariate norm
test. Quotient by equality in the actual phase field before counting. Weak
lines independently contribute at most three board sites apiece.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
import json,runpy,sys
from flint import fmpz_poly,nmod_poly
here=Path(__file__).resolve().parent
mod=runpy.run_path(str(here/'five-chord-models.py'))
grade=runpy.run_path(str(here/'three-old-grade.py'))
P=fmpz_poly

def project(i, refine_generic=False, return_records=False):
    pins,D,old,k,norm,axes=mod['geometry'](i);ban=mod['guard'](i)
    def pos():
        for a,b,c in combinations(range(5),3):
            x,y=pins[a]
            A,B=2*(pins[b][0]-x),2*k*(pins[b][1]-y)
            C,F=2*(pins[c][0]-x),2*k*(pins[c][1]-y)
            d=A*F-B*C
            for h,j,l in product(old,repeat=3):
                X=(h-j)*F-(h-l)*B;Y=A*(h-l)-C*(h-j)
                yield X,Y,d,norm(X-x*d,Y-y*d)-h*d*d
        for dx,dy in axes:
            for (x,y),(v,w) in combinations(pins,2):
                d=2*(dx*(v-x)+k*dy*(w-y))
                if not d:continue
                for h,j in product(old,repeat=2):
                    if h==j:continue
                    X,Y=(h-j)*dx,(h-j)*dy
                    yield X,Y,d,norm(X-x*d,Y-y*d)-h*d*d
    def coeff(f):return tuple(map(int,f))
    records=list(pos())
    if return_records:return records
    generic=[];table=defaultdict(set)
    @lru_cache(maxsize=None)
    def factors(c):
        return [coeff(f) for f,_ in P(list(c)).factor()[1] if grade['core']['boundary']['has_real_root'](coeff(f))]
    def project_poly(p):
        p=p//p.gcd(p.derivative());p=p//p.gcd(ban)
        return factors(coeff(p//p.content())) if p.degree()>0 else []
    for j,(x,y,d,q) in enumerate(records):
        circle=norm(x,y)-D*D*d*d
        if not circle or (not x and not y):continue
        if not q:
            generic.append(j);continue
        for f in project_poly(q):
            F=P(list(f))
            if d%F and circle%F and (x%F or y%F):table[f].add(j)
    for (a,b),(x,y) in combinations(axes,2):
        for f in project_poly(a*y-b*x):table[f]
    def pool(f=None):
        F=P(list(f)) if f is not None else None
        zero=lambda a:not a if F is None else not (a%F)
        W=[]
        for x,y in axes:
            if any(zero(x*b-y*a) for a,b in W):continue
            levels=[]
            for a,b in pins:
                z=a*x+k*b*y
                if not any(zero(z-v) for v in levels):levels.append(z)
            if len(levels)<=3:W.append((x,y))
        def on(x,y):return any(zero(x*b-y*a) for a,b in W)
        occupied=sum(on(x,y) for x,y in pins)
        pts=[];ids=[]
        for j in generic+(list(table[f]) if f is not None else []):
            x,y,d,q=records[j]
            if zero(d) or on(x,y) or zero(norm(x,y)-D*D*d*d):continue
            if any(zero(x*v-d*a) and zero(y*v-d*b) for a,b,v in pts):continue
            pts.append((x,y,d));ids.append(j)
        return W,occupied,pts,ids
    W,occupied,pts,ids=pool()
    # When there is no weak line, the center needs its own slot.
    def allowance(W,occupied):return max(1,(3*len(W)-occupied))
    generic_upper=5+len(pts)+allowance(W,occupied)
    generic_certificate=None
    if refine_generic and generic_upper>=17:
        fixed=[(x,y,P([1])) for x,y in pins]+pts
        def length(a,b):
            x,y,d=a;u,v,e=b
            n=norm(x*e-u*d,y*e-v*d);q=(d*e)**2
            g=n.gcd(q);return n//g,q//g
        E=[[length(x,y) for y in fixed[:j]] for j,x in enumerate(fixed)]
        def same(a,b):return a[0]*b[1]==b[0]*a[1]
        def canon(a):
            u,d=a;sgn=1 if d.leading_coefficient()>0 else -1
            return (coeff(sgn*u),coeff(sgn*d))
        color=[];index={};edge=[]
        for row in E:
            ids=[]
            for value in row:
                key=canon(value)
                if key not in index:index[key]=len(color);color.append(value)
                ids.append(index[key])
            edge.append(ids)
        marked=tuple(range(5));initial={edge[b][a] for a,b in combinations(marked,2)}
        assert len(initial)==5
        target=17-allowance(W,occupied)
        critical=set();witness=None;nvisit=0
        def dfs(chosen,start,current):
            nonlocal witness,nvisit
            nvisit+=1
            if len(chosen)>=target:
                witness=list(chosen);return
            for j in range(start,len(fixed)):
                if len(chosen)+len(fixed)-j<target:break
                ids=current|{edge[j][a] for a in chosen}
                if len(ids)<=8:
                    dfs(chosen+(j,),j+1,ids)
                    if witness is not None:return
                else:
                    critical.update(combinations(sorted(ids)[:9],2))
        dfs(marked,5,initial)
        extra_fields=set()
        if witness is None:
            for a,b in critical:
                n,q=color[a];m,d=color[b]
                t=n*d-m*q
                assert t
                extra_fields.update(project_poly(t))
            for f in extra_fields:table[f]
        generic_certificate=dict(required=target,visited=nvisit,comparisons=len(critical),
                                 new_fields=len(extra_fields),generic_witness=witness)
    res=[]
    for f in sorted(table):
        W,occupied,pts,ids=pool(f)
        extra=allowance(W,occupied); upper=5+len(pts)
        p=u=None
        if upper+extra>=17 and pts:
            for p0 in (1009,2017,2521,3373,7561,10009,15121,20161,65521,65537,131071,524287):
                for root,_ in nmod_poly(list(f),p0).roots():
                    u0=int(root);ev=lambda v:grade['eval_mod'](v,u0,p0)
                    if not ev(D) or any(not ev(d) for _,_,d in pts):continue
                    points=[(ev(x),ev(y)) for x,y in pins]
                    points+=[(ev(x)*pow(ev(d),-1,p0)%p0,ev(y)*pow(ev(d),-1,p0)%p0) for x,y,d in pts]
                    upper,_=grade['grade_positions'](points,5,k,p0);p=p0;u=u0
                    break
                if p:break
        res.append(dict(phase=f,weak=len(W),marked_on_lines=occupied,off_line_words=ids,
                        prime=p,residue=u,upper=upper+extra))
    return dict(model=i,words=len(records),generic_words=generic,generic_offline=pool()[3],
             generic_weak=len(pool()[0]),generic_upper=generic_upper,generic_certificate=generic_certificate,grades=res,
             residual=[r['phase'] for r in res if r['upper']>=17])
if __name__=='__main__':
    print(json.dumps(project(int(sys.argv[1]), "--refine" in sys.argv[2:]),separators=(',',':')))

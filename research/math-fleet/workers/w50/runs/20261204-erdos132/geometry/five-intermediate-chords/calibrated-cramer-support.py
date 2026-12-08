"""Exact angular support of calibrated six-point frames with seven named colors.

Every extra point other than the circle center uses a named color on at least
three of the five pins. Solve those three equations by Cramer's rule. Their
quadratic consistency condition, in the seed's function field, cuts out a
finite list of phases unless it vanishes identically. Handle generic rows by
the seven-color guard at all six marked points. A common denominator is
nonzero for all admitted real phases since any three distinct pins on the
circle are noncollinear. All coefficient lists use ascending powers.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import isqrt
from pathlib import Path
import json, runpy, sys
from flint import fmpz_poly

lib=runpy.run_path(str(Path(__file__).with_name('calibrated-pair-incidences.py')))
P=fmpz_poly
O=P([]);I=P([1])

def radical(discriminant):
    if not discriminant:
        return O,O,[0]
    unit,factors=discriminant.factor()
    square=I;free=P([unit])
    for f,n in factors:
        square*=f**(n//2)
        if n%2: free*=f
    assert square*square*free==discriminant
    if free.degree()==0 and int(free[0])>=0:
        t=isqrt(int(free[0]))
        if t*t==int(free[0]): return square,free,[t,-t]
    return square,free,[None]

def project(model, index, seed_only=False):
    pins,D,old,k,_=lib['geometry_model'](model)
    S=lib['templates'](model)[index]
    q0,q1,q2=S['Q'];L=S['L']
    sq,free,branches=radical(q1*q1-4*q2*q0)
    guard=lib['excluded_phase'](model)*L*q2
    size=len(old)+3
    budget=8-size
    assert budget in (0,1)
    triples=list(combinations(range(5),3)) if budget else [(0,1,2)]
    for i,j,l in triples:
        x,y=pins[i];a,b=pins[j];v,w=pins[l]
        guard*=(a-x)*(w-y)-(b-y)*(v-x)
    guard=guard//guard.gcd(guard.derivative())
    def add(a,b):return a[0]+b[0],a[1]+b[1]
    def sub(a,b):return a[0]-b[0],a[1]-b[1]
    def by(a,p):return a[0]*p,a[1]*p
    def mul(a,b):return a[0]*b[0]+free*a[1]*b[1],a[0]*b[1]+a[1]*b[0]
    def nn(a):return bool(a[0]) or bool(a[1])
    def code(p):return tuple(map(int,p))
    def canonical(v):
        g=O
        for a in v: g=g.gcd(a)
        if v[-1].leading_coefficient()<0:g=-g
        return tuple(code(a//g) for a in v)
    @lru_cache(maxsize=None)
    def real_factors(coeff):
        return tuple(code(t) for t,_ in P(list(coeff)).factor()[1]
                     if lib['boundary']['has_real_root'](code(t)))
    def norm_poly(ab):
        return ab[0]*ab[0]-free*ab[1]*ab[1] if ab[1] else ab[0]
    def eligible_poly(ab):
        n=norm_poly(ab)
        if not n:raise ArithmeticError('zero norm of nonzero element')
        n=n//n.gcd(n.derivative())
        return n//n.gcd(guard)
    def real_support(n):
        return real_factors(code(n//n.content())) if n.degree()>0 else ()
    def factors(ab):return real_support(eligible_poly(ab))
    def sqdist(x,y):return add(mul(x,x),by(mul(y,y),k))
    phases=set();summaries=[];rows_by_field=defaultdict(set);generic_all=set()
    for root in branches:
        den=2*q2*L
        def seedval(ab):
            a,b=ab
            z=2*q2*a-q1*b;w=sq*b
            return (z,w) if root is None else (z+root*w,O)
        seed=[seedval(v) for v in (S['X'],S['Y'])]
        hue=[(h*den,O) for h in old]+[seedval(v) for v in S['hues']]
        g=den
        for h in (*seed,*hue):
            for t in h:g=g.gcd(t)
        den=den//g;seed=[(a//g,b//g) for a,b in seed];hue=[(a//g,b//g) for a,b in hue]
        def dist(a,b):
            x,y,d=a;u,v,e=b
            return sqdist(sub(by(x,e),by(u,d)),sub(by(y,e),by(v,d))),(d*e)**2
        def equiv(a,b):return not nn(sub(by(a[0],b[1]),by(b[0],a[1])))
        def hue_delta(a,b):return sub(by(a[0],b[1]),by(b[0],a[1]))
        hp=[(v,den) for v in hue]
        fixed=[((a,O),(b,O),I) for a,b in pins]+[(*seed,den)]
        center=((O,O),(O,O),I)
        if (any(not nn(a) for a in hue) or any(not nn(sub(a,b)) for a,b in combinations(hue,2))
             or equiv(dist(fixed[-1],center),((D*D,O),I))):
            summaries.append({'root':root,'valid':False});continue
        if seed_only:
            summaries.append({'root':root,'valid':True});continue
        def key(p):
            x,y,d=p
            return canonical([*x,*y,d])
        base_keys={key(z) for z in fixed+[center]}
        generic={};events=defaultdict(set)
        counts=[0,0,0]
        def mark(ab,word):
            for f in factors(ab):events[f].add(word)
        for htr,(i,j,l) in enumerate(triples):
            x,y=pins[i]
            A,B=2*(pins[j][0]-x),2*k*(pins[j][1]-y)
            C,F=2*(pins[l][0]-x),2*k*(pins[l][1]-y)
            det=A*F-B*C;d=det*den
            for a,b,c in product(range(size),repeat=3):
                if a==b==c:continue
                word=((htr*size+a)*size+b)*size+c
                e,f=sub(hue[a],hue[b]),sub(hue[a],hue[c])
                X=sub(by(e,F),by(f,B));Y=sub(by(f,A),by(e,C))
                ex,ey=sub(X,(d*x,O)),sub(Y,(d*y,O))
                resid=sub(sqdist(ex,ey),by(hue[a],det*d))
                if nn(resid):
                    if budget:
                        mark(resid,word)
                    else:
                        # At a true word every remaining pin spoke must be
                        # named. Subtract its circle equation from that for
                        # pin i before taking the field norm. Each surviving
                        # irreducible must divide a member of each group.
                        support=eligible_poly(resid)
                        for z in range(5):
                            if support.degree()<1:break
                            if z in (i,j,l):continue
                            dx,dy=x-pins[z][0],y-pins[z][1]
                            delta=by(add(by(X,dx),by(Y,k*dy)),2)
                            choices=[add(by(sub(hue[a],h),det),delta) for h in hue]
                            if any(not nn(t) for t in choices):continue
                            excluded=support
                            for t in choices:
                                excluded=excluded//excluded.gcd(norm_poly(t))
                                if excluded.degree()<1:break
                            support=support//excluded
                        for f0 in real_support(support):events[f0].add(word)
                    counts[0]+=1;continue
                pt=(X,Y,d);pkey=key(pt)
                if pkey in base_keys:continue
                ds=[dist(pt,z) for z in fixed]
                fresh=[]
                for z in ds:
                    if not any(equiv(z,h) for h in hp+fresh):fresh.append(z)
                if len(fresh)>budget:
                    chosen=fresh[:budget+1]
                    for left,right in list(combinations(chosen,2))+[(z,h) for z in chosen for h in hp]:
                        mark(hue_delta(left,right),word)
                    counts[1]+=1;continue
                if pkey not in generic:generic[pkey]=(pt,word)
                counts[2]+=1
        pts=fixed+[center]+[x for x,_ in generic.values()]
        generic_ids=[word for _,word in generic.values()]
        generic_all.update(generic_ids)
        palette_cut=set();visits=0
        edges=[[dist(p,q) for q in pts[:i]] for i,p in enumerate(pts)]
        def extend(actual,chosen,i):
            hs=actual.copy()
            for j in chosen:
                v=edges[i][j]
                if not any(equiv(v,h) for h in hs):hs.append(v)
                if len(hs)==9:break
            return hs
        cap=6
        def maximum(chosen,start,actual):
            nonlocal cap
            cap=max(cap,len(chosen))
            for i in range(start,len(pts)):
                if len(chosen)+len(pts)-i<=cap:break
                hs=extend(actual,chosen,i)
                if len(hs)<=8:maximum(chosen+[i],i+1,hs)
        maximum(list(range(6)),6,hp)
        if cap>=17:
            raise ArithmeticError('generic 17-point graph needs a multiplicity check')
        def cut(chosen,start,actual):
            nonlocal visits
            visits+=1
            for i in range(start,len(pts)):
                if len(chosen)+len(pts)-i<=cap:break
                hs=extend(actual,chosen,i)
                if len(hs)<=8:cut(chosen+[i],i+1,hs)
                else:
                    for u,v in combinations(hs,2):palette_cut.update(factors(hue_delta(u,v)))
        cut(list(range(6)),6,hp)
        # All generic identities persist under specialization. Outside these
        # collision fields their maximum is cap. Every other extra site
        # must choose a different Cramer word which is possible at this phase.
        keep={f for f,ids in events.items() if cap+len(ids)>=17}
        retained=keep|palette_cut
        phases.update(retained)
        for f,ids in events.items():
            rows_by_field[f].update(ids)
        summaries.append(dict(root=root,valid=True,rows=counts,generic_words=generic_ids,
            generic_bank=len(pts),generic_maximum=cap,raw_fields=len(events),
            retained_fields=len(keep),palette_walk=visits,collision_fields=len(palette_cut)))
    return dict(model=model,seed=index,triples=len(triples),words_per_triple=size**3,branches=summaries,
                generic_words=sorted(generic_all),phases=[dict(phase=list(t),words=sorted(rows_by_field[t])) for t in sorted(phases)])

if __name__=='__main__':
    ans=project(sys.argv[1],int(sys.argv[2]))
    print(json.dumps(ans,separators=(',',':')))

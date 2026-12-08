"""Check one calibrated high-spoke seed on an irreducible real angular phase.

Seven distinct, nonzero marked colors modulo p suffice to deduplicate sites:
if actual sites collide, their positive distance gives the eighth color
residue zero. All positive colors then have distinct residues. Three of the
five noncollinear pins avoid both sites, and recover the coincident sites.
"""
from itertools import combinations,product,permutations,chain
from pathlib import Path
from collections import Counter
from functools import lru_cache
import argparse,json,runpy
from flint import fmpz_poly,nmod_poly,fmpz

def nearby(name):
    return runpy.run_path(str(Path(__file__).with_name(name)))
pair=nearby('calibrated-pair-incidences.py')
core=pair['core']
prior=nearby('weak-old-fibers.py')
Residue=prior['Residue']
ev=prior['ev']
ONE=fmpz_poly([1])


def phase_matches(ledger,generic):
    assert (ledger['model'],ledger['seed'])==(generic['model'],generic['seed'])
    polys=[(r['p'],r['pairs']) for r in ledger['polynomials']]+[(q,[]) for q in generic['phaseEvents']]
    ans={}
    wild={(t,j) for t,j,_ in ledger['wild']}
    for co,ids in polys:
        f=fmpz_poly([int(x) for x in co])
        assert f.degree()>0
        for g,_ in f.factor()[1]:
            q=tuple(map(int,g))
            if pair['boundary']['has_real_root'](q):
                ans.setdefault(q,set(wild)).update(map(tuple,ids))
    return ans


def board_grade(pins,S,hues,k,K,words=None):
    p=K.p
    def dist(x,y):
        return K.add(K.square(K.sub(x[0],y[0])),K.scale(K.square(K.sub(x[1],y[1])),k))
    marked=pins+[S]; base=set(hues)
    assert len(base) in (7,8) and 0 not in base
    room=8-len(base)
    assert {dist(a,b) for a,b in combinations(marked,2)}==base
    pts=set()
    def accept(x):
        if x not in marked and len({dist(x,y) for y in marked}-base)<=room:
            pts.add(x)
    accept((0,0))
    triples=list(combinations(range(5),3)) if room else [(0,1,2)]
    subset=[[] for _ in triples]
    if words is not None:
        for word in sorted(set(words)):
            tr,c=divmod(word,len(hues));tr,b=divmod(tr,len(hues));tr,a=divmod(tr,len(hues))
            assert 0<=tr<len(triples)
            subset[tr].append((hues[a],hues[b],hues[c]))
    for tr,(i,j,l) in enumerate(triples):
        x,y=pins[i]
        A,B=2*(pins[j][0]-x)%p,2*k*(pins[j][1]-y)%p
        C,F=2*(pins[l][0]-x)%p,2*k*(pins[l][1]-y)%p
        den=(A*F-B*C)%p
        if not den:
            return None
        iv=pow(den,-1,p)
        A,B,C,F=(n*iv%p for n in (A,B,C,F))
        for a,b,c in (product(hues,repeat=3) if words is None else subset[tr]):
            e=K.sub(a,b);f=K.sub(a,c)
            z=(K.sub(K.scale(e,F),K.scale(f,B)),K.sub(K.scale(f,A),K.scale(e,C)))
            if z not in pts and dist(z,pins[i])==a:
                accept(z)
    P=marked+sorted(pts)
    edges=[[dist(a,b) for b in P[:i]] for i,a in enumerate(P)]
    M=len(marked); marked_ids=tuple(range(M))
    best=M; hist=Counter()
    def visit(chosen,start,hue):
        nonlocal best
        best=max(best,len(chosen))
        if len(chosen)>=17:
            freq=Counter(edges[i][j] for j,i in combinations(chosen,2))
            hist[len(chosen),sum(v<=len(chosen) for v in freq.values())]+=1
        for i in range(start,len(P)):
            bound=len(chosen)+len(P)-i
            if bound<=best and bound<17:
                break
            next_hue=hue
            for j in chosen:
                d=edges[i][j]
                if d not in base:
                    if not room or (next_hue is not None and d!=next_hue):
                        break
                    next_hue=d
            else:
                visit(chosen+(i,),i+1,next_hue)
    visit(marked_ids,M,None)
    return dict(extra=len(pts),maximum=best,large=[[a,b,c] for (a,b),c in sorted(hist.items())])


def rich_screen(pins,S,hues,possible,bank,val,K,k,threshold):
    p=K.p;palette=set(hues)
    patterns=list(product(combinations(range(3),2),permutations(range(3),2)))
    marked=pins+[S];points=set()
    def dist(x,y):
        return K.add(K.square(K.sub(x[0],y[0])),K.scale(K.square(K.sub(x[1],y[1])),k))
    for idx,j in possible:
        T=bank[idx]; L=val(T['L'])
        if not L or not val(T['Q'][2]):
            return None
        (i,l),(h,m)=patterns[j]
        def tgt(at):
            z,b=T['hues'][at]
            return val(z),val(b)
        a,b=tgt(h);A,B=tgt(m)
        c=K.sub(K.scale(hues[4+i],L),a)
        C=K.sub(K.scale(hues[4+l],L),A)
        if b:
            roots=[K.scale(c,pow(b,-1,p))]
        elif B:
            roots=[K.scale(C,pow(B,-1,p))]
        else:
            if c or C:
                continue
            roots=K.roots(val(T['Q'][2]),val(T['Q'][1]),val(T['Q'][0]))
        inv=pow(L,-1,p)
        for v in roots:
            if K.scale(v,b)!=c or K.scale(v,B)!=C:
                continue
            a0,a1,a2=map(val,T['Q'])
            if K.add(a0,K.add(K.scale(v,a1),K.scale(K.square(v),a2))):
                continue
            z=tuple(K.scale(K.add(val(x),K.scale(v,val(y))),inv) for x,y in (T['X'],T['Y']))
            if z not in marked and len(palette|{dist(z,t) for t in marked})<=8:
                points.add(z)
    pts=sorted(points)
    fresh=[{dist(z,t) for t in marked}-palette for z in pts]
    edge=[[dist(x,y) for y in pts[:i]] for i,x in enumerate(pts)]
    best=0
    def visit(chosen,start,extra):
        nonlocal best
        best=max(best,len(chosen))
        if best>=threshold:
            return
        for i in range(start,len(pts)):
            if len(chosen)+len(pts)-i<=best:
                break
            nxt=extra|fresh[i]|({edge[i][j] for j in chosen}-palette)
            if len(nxt)<=1:
                visit(chosen+(i,),i+1,nxt)
                if best>=threshold:
                    return
    visit((),0,set())
    return len(pts),best


def grade_phase(model,S,co,possible=None,bank=None,words=None):
    pins,D,old,k,_=pair['geometry_model'](model)
    f=fmpz_poly(list(co))
    def zero(g):
        return not g or g.gcd(f).degree()==f.degree()
    L=S['L']; Q=S['Q']
    disc=Q[1]*Q[1]-4*Q[0]*Q[2]
    truly_double=zero(disc)
    hue_forms=[(h*L,0*L) for h in old]+S['hues']
    guards=hue_forms+[(a-c,b-d) for (a,b),(c,d) in combinations(hue_forms,2)]
    _,i,h,_,_=S['tag']
    circle=((old[h]-2*D*D)*L+2*(pins[i][0]*S['X'][0]+k*pins[i][1]*S['Y'][0]),
            2*(pins[i][0]*S['X'][1]+k*pins[i][1]*S['Y'][1]))
    if zero(L) or zero(Q[2]):
        raise ValueError('singular frame on selected real phase')
    @lru_cache(maxsize=None)
    def ident(a0,b0):
        a,b=fmpz_poly(list(a0)),fmpz_poly(list(b0))
        return zero(a),zero(b),zero(Q[0]*b*b-Q[1]*a*b+Q[2]*a*a)
    def values(g):
        return tuple(map(int,g))
    initial_primes=(1009,2017,2521,3373,7561,10009,15121,20161,65521,65537,131071,524287,998244353)
    more_primes=(p for p in range(1201,5000,2) if p not in initial_primes and fmpz(p).is_prime())
    for p in chain(initial_primes,more_primes):
        if not fmpz(p).is_prime() or int(f.leading_coefficient())%p==0:
            continue
        for rt,_ in nmod_poly(list(co),p).roots():
            u=int(rt); val=lambda g:ev(g,u,p)
            if not val(f.derivative()):
                continue
            if val(L)==0 or val(D)==0 or val(Q[2])==0 or (val(disc)==0)!=truly_double:
                continue
            pins0=[(val(x),val(y)) for x,y in pins]
            if any(((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]))%p==0 for a,b,c in combinations(pins0,3)):
                continue
            K=Residue(p); inv=pow(val(L),-1,p)
            roots=K.roots(val(Q[2]),val(Q[1]),val(Q[0]))
            result=[];degenerate=0
            for r in roots:
                linear=lambda ab:K.add(val(ab[0]),K.scale(r,val(ab[1])))
                def true_zero(ab):
                    if linear(ab)!=0:
                        return False
                    a,b=ab
                    za,zb,zr=ident(values(a),values(b))
                    if zb:
                        return za
                    return val(b)!=0 and zr
                if true_zero(circle) or any(true_zero(g) for g in guards):
                    degenerate+=1;continue
                H=[K.scale(linear(z),inv) for z in hue_forms]
                if len(set(H))!=len(old)+3 or 0 in H:
                    break
                center=(K.scale(linear(S['X']),inv),K.scale(linear(S['Y']),inv))
                if possible is not None and model=='ap':
                    required=3
                    high=rich_screen(pins0,center,H,possible,bank,val,K,k,required)
                    if high is not None and high[1]<required:
                        result.append(dict(seed=r,rich_candidates=high[0],rich_upper=high[1],required=required))
                        continue
                grade=board_grade(pins0,center,H,k,K,words)
                if grade is None or any(z<2 for _,z,_ in grade['large']):
                    break
                result.append(dict(seed=r,**grade))
            else:
                return dict(phase=co,prime=p,residue=u,degenerate=degenerate,roots=len(roots),grades=result)
    return dict(phase=co,pending=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('ledger');cli.add_argument('generic')
    cli.add_argument('first',type=int);cli.add_argument('end',type=int)
    a=cli.parse_args();d=json.loads(Path(a.ledger).read_text());g=json.loads(Path(a.generic).read_text())
    active=phase_matches(d,g);fs=sorted(active)
    bank=pair['templates'](d['model']);S=bank[d['seed']]
    result=[grade_phase(d['model'],S,q,active[q],bank) for q in fs[a.first:a.end]]
    print(json.dumps(dict(model=d['model'],seed=d['seed'],factors=len(fs),first=a.first,
                          end=min(len(fs),a.end),results=result),separators=(',',':')))

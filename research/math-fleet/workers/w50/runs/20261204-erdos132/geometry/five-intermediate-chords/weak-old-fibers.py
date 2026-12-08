"""Grade the three weak bisectors, adjoining quadratics over a fixed AP phase.

Only the residual observers with one old hue on a three-level bisector are
added. Preservation of each discriminant and pairwise quadratic resultant
checks that the characteristic-p sieve keeps every possible original site.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse,json,runpy
from flint import fmpz_poly,nmod_poly,fmpz
from sympy.ntheory.residue_ntheory import sqrt_mod

def adjacent(name):
    return runpy.run_path(str(Path(__file__).with_name(name)))
core=adjacent("three-old-spokes.py")
ev=adjacent("three-old-grade.py")["eval_mod"]


def weak_lines(model):
    pins,D,old,k,norm=core["geometry"](model)
    axes=[]
    for p,q in combinations(pins,2):
        dx,dy=k*(q[1]-p[1]),p[0]-q[0]
        if any(dx*y==dy*x for x,y,*_ in axes):
            continue
        levels=[]
        for x,y in pins:
            b=-2*(x*dx+k*y*dy)
            if b not in levels:
                levels.append(b)
        axes.append((dx,dy,levels))
    weak=[]
    for dx,dy,levels in axes:
        if len(levels)!=3:
            continue
        A=norm(dx,dy)
        # Final virtual quadratic removes sites on the marked circle.
        polys=[(b,D*D-h) for b in levels for h in old]+[(0*D,-D*D)]
        tests=[A,*(b*b-4*A*c for b,c in polys),*(c for b,c in polys)]
        for (b,c),(B,C) in combinations(polys,2):
            h=b-B
            j=c-C
            tests.extend((h,j,A*j*j-b*j*h+c*h*h))
        weak.append((dx,dy,A,polys,tests))
    assert len(weak)==3
    return weak


class Residue:
    def __init__(self,p):
        self.p=p
        self.delta=next(a for a in range(2,p) if pow(a,(p-1)//2,p)==p-1)
    def make(self,a,b=0):
        return a%self.p+self.p*(b%self.p)
    def sub(self,x,y):
        p=self.p
        return self.make(x%p-y%p,x//p-y//p)
    def add(self,x,y):
        p=self.p
        return self.make(x%p+y%p,x//p+y//p)
    def scale(self,x,a):
        p=self.p
        return self.make(a*(x%p),a*(x//p))
    def mul(self,x,y):
        p=self.p;a,b=x%p,x//p;c,d=y%p,y//p
        return self.make(a*c+self.delta*b*d,a*d+b*c)
    def square(self,x):
        p=self.p; a=x%p; b=x//p
        return self.make(a*a+self.delta*b*b,2*a*b)
    @lru_cache(maxsize=None)
    def roots(self,A,b,c):
        p=self.p
        disc=(b*b-4*A*c)%p
        inv=pow(2*A,-1,p)
        if not disc:
            return [self.make(-b*inv)]
        if pow(disc,(p-1)//2,p)==1:
            a=int(sqrt_mod(disc,p))
            return [self.make((-b+a)*inv),self.make((-b-a)*inv)]
        v=int(sqrt_mod(disc*pow(self.delta,-1,p)%p,p))
        return [self.make(-b*inv,v*inv),self.make(-b*inv,-v*inv)]


def grade_subsets(P,marked,kind,baseline,K,k):
    def distance(p,q):
        return K.add(K.square(K.sub(p[0],q[0])),K.scale(K.square(K.sub(p[1],q[1])),k))
    E=[[distance(x,y) for y in P[:i]] for i,x in enumerate(P)]
    seed=tuple(range(marked)); hues=Counter(E[i][j] for j,i in combinations(seed,2))
    hist=Counter(); maximum=marked
    def visit(board,start,counts,ax):
        nonlocal maximum
        maximum=max(maximum,len(board))
        if len(board)>=17:
            hist[len(board),sum(v<=len(board) for v in counts.values())]+=1
        for i in range(start,len(P)):
            if len(board)+len(P)-i<=maximum and len(board)+len(P)-i<17:
                break
            new_axes=tuple(ax[a]+(a in kind[i]) for a in range(len(ax)))
            if max(new_axes,default=0)>3:
                continue
            t=counts.copy()
            t.update(E[i][j] for j in board)
            if len(t)<=8:
                visit(board+(i,),i+1,t,new_axes)
    visit(seed,marked,hues,tuple(baseline))
    return maximum,[[a,b,c] for (a,b),c in sorted(hist.items())]


def grade_shape(model, src, generic, templ, weak):
    pins,D,old,k,_=core["geometry"](model)
    poly=src["phase"]; f=fmpz_poly(poly)
    @lru_cache(maxsize=None)
    def vanish_coeffs(s):
        return fmpz_poly(list(s)).gcd(f).degree()==f.degree()
    def zero(g):
        return not g or vanish_coeffs(tuple(map(int,g)))
    ids=[i for i in generic+src["ids"] if all(not zero(g) for g in templ[i][3])]
    actual=[([zero(q) for q in tests],sum(zero(x*dy-y*dx) for x,y in pins)) for dx,dy,A,polys,tests in weak]
    for p in (1009,2017,2521,3361,7561,10009,15121,20161,65521,65537,131071,524287,998244353):
        if not fmpz(p).is_prime():
            continue
        for root,_ in nmod_poly(poly,p).roots():
            t=int(root)
            val=lambda g:ev(g,t,p)
            ov=list(map(val,old))
            if not val(D) or len(set(ov))!=4 or 0 in ov:
                continue
            if any([val(q)==0 for q in w[4]]!=x[0] for x,w in zip(actual,weak)):
                continue
            K=Residue(p)
            pts=[(val(x),val(y)) for x,y in pins]+[(0,0)]
            kind=[() for _ in pins]+[(0,1,2)]
            for i in ids:
                X,Y,d=templ[i][1]
                if not val(d):
                    break
                iv=pow(val(d),-1,p)
                pts.append((val(X)*iv%p,val(Y)*iv%p))
                kind.append(tuple(j for j,(dx,dy,*_) in enumerate(weak) if zero(X*dy-Y*dx)))
            else:
                counts=[]
                for j,(dx,dy,A,polys,_) in enumerate(weak):
                    rootsets=[set(K.roots(val(A),val(b),val(c))) for b,c in polys]
                    cnt=0
                    for i,group in enumerate(rootsets[:-1]):
                        for r in group:
                            if not r or r in rootsets[-1] or any(r in q for l,q in enumerate(rootsets[:-1]) if i!=l):
                                continue
                            pts.append((K.scale(r,val(dx)),K.scale(r,val(dy))))
                            kind.append((j,));cnt+=1
                    counts.append(cnt)
                maximum,large=grade_subsets(pts,5,kind,[v for _,v in actual],K,k)
                if all(z>=2 for _,z,_ in large):
                    return dict(phase=poly,prime=p,residue=t,strong=len(ids),weak=counts,upper=maximum,large=large)
    return dict(phase=poly,pending=True)


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("supports"); cli.add_argument("strong_grade")
    cli.add_argument("first",type=int); cli.add_argument("end",type=int)
    cli.add_argument("--small-strong",action="store_true",help="grade the remaining phases whose rational bank has fewer than eight places")
    a=cli.parse_args()
    d=json.loads(Path(a.supports).read_text()); prior=json.loads(Path(a.strong_grade).read_text())
    model=d["model"]; weak=weak_lines(model)
    by_phase={tuple(v["phase"]):v for v in d["exceptional"]}
    selected=[v for v in prior["grades"] if (v["upper"]+9<17)==a.small_strong]
    templ=list(core["combined_templates"](model,True))
    results=[grade_shape(model,by_phase[tuple(v["phase"])],d["generic"],templ,weak) for v in selected[a.first:a.end]]
    print(json.dumps(dict(model=model,first=a.first,end=min(a.end,len(selected)),total=len(selected),results=results),separators=(",",":")))

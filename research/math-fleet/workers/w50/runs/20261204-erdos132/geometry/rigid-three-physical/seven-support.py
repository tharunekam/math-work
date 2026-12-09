"""Necessary characteristic-zero first-coordinate supports for seven-colour sixth markers."""
import itertools,json,sys,time
from pathlib import Path
from collections import Counter
from functools import lru_cache
from flint import fmpz_mpoly_ctx,fmpz_poly as ZP,nmod_poly
P=Path(__file__).resolve().parent
models=json.loads((P.parent/'center-four-rim/low-angular-models.json').read_text())
C=fmpz_mpoly_ctx.get(('x','w'));X,W=C.gens();ZERO=C.constant(0);ONE=C.constant(1)
pairs=list(itertools.combinations(range(6),2))

class Chart:
    def __init__(self,m,name,p=1000081):
        self.model=m;self.name=name;self.p=p
        row=models[m];h=row['torsion'];self.phi=C.from_dict({(0,i):int(v) for i,v in enumerate(ZP.cyclotomic(h)) if v})
        self.w=next(v for v in (pow(t,(p-1)//h,p) for t in range(1,p)) if all(pow(v,z,p)!=1 for z in range(1,h)))
        self.pw=[pow(self.w,k,p) for k in range(int(self.phi.degrees()[1]))]
        pin=[(ZERO,ZERO)]+[(self.red(W**(t%h)),self.red(W**((-t)%h))) for _,t in row['pins']]
        old=[]
        for i,j in itertools.combinations(range(5),2):
            a=pin[i];b=pin[j];d=self.red((a[0]-b[0])*(a[1]-b[1]))
            if d not in old:old.append(d)
        kind,ii,jj=name.split('-');i,j=int(ii),int(jj);a,b=pin[i]
        if kind=='circle':
            self.J=X-a;B=self.red(b*self.J+old[j])
        else:
            u,v=pin[j];self.J=u-a;B=self.red(u*v-a*b-(v-b)*X)
        self.S=[(self.red(x*self.J),self.red(y*self.J)) for x,y in pin]+[(self.red(X*self.J),B)]
        self.H=[]
        for i,j in pairs:
            a,b=self.S[i];c,d=self.S[j];h=self.red((a-c)*(b-d))
            if h not in self.H:self.H.append(h)
        assert len(self.H)==7
        self.old=[self.red(t*self.J*self.J) for t in old]
        self.invalidRoots=[ZERO]+[self.red(W**k) for k in range(row['torsion'])]
        self.simple_mod_cache={};self.stripped={}
        self.norm_cache={};self.mod_cache={};self.norm_factors={};self.fibers={};self.exceptional=set()
    def red(self,f):return f%self.phi
    def raw_mod(self,f):
        key=str(f)
        if key in self.simple_mod_cache:return self.simple_mod_cache[key]
        p=self.p; vals=[0]*(max(0,f.degrees()[0])+1)
        for (i,k),v in f.to_dict().items():vals[i]=(vals[i]+self.pw[k]*int(v))%p
        g=nmod_poly(vals,p);self.simple_mod_cache[key]=g;return g
    def strip_forbidden(self,f):
        # The marker cannot be the center or a point on the original unit
        # circle. Divide exact linear factors only at those forbidden values.
        key=str(f)
        if key in self.stripped:return self.stripped[key]
        for r in self.invalidRoots:
            if f.degrees()[0]<=0:break
            rm=int(self.raw_mod(r)(0))
            if self.raw_mod(f)(rm):continue
            divisor=X-r
            while f.degrees()[0]>0:
                q,rem=divmod(f,divisor)
                if self.red(rem):break
                f=self.red(q)
        self.stripped[key]=f;return f
    def mod(self,f):return self.raw_mod(self.strip_forbidden(f))
    def roots(self,f):
        assert f
        f=self.strip_forbidden(f);s=str(f)
        if s not in self.norm_cache:
            z=f.resultant(self.phi,'w');c=z.to_dict();pol=ZP([c.get((i,0),0) for i in range(z.degrees()[0]+1)])
            assert pol
            self.norm_cache[s]={tuple(map(int,f.coeffs())) for f,e in pol.factor()[1]}
        return self.norm_cache[s]
    def chartLine(self,i,j):
        x,y=self.S[i];u,v=self.S[j];return v-y,u-x,self.red(u*v-x*y)
    def triple(self,i,j,k):
        a,b,c=self.chartLine(i,j);u,v,z=self.chartLine(i,k)
        return a,b,c,u,v,z,self.red(a*v-b*u)
    def loc(self,missing):
        named=[j for j in range(6) if j not in missing]
        isfree=len(missing)>=3
        triples=itertools.combinations(missing if isfree else named,3)
        for i,j,k in triples:
            a,b,c,u,v,z,D=self.triple(i,j,k)
            if D:break
        else:
            # Three collinear distinct sites cannot share a positive circle.
            assert isfree;return
        # The selected true noncollinear triple is generic. Any parameter at
        # which its determinant vanishes is separately processed as an exception.
        self.exceptional.update(self.roots(D))
        for L in ([None] if isfree else itertools.product(range(7),repeat=3)):
            if isfree:C0,E0=c,z
            else:
                h,g,s=(self.H[n] for n in L);C0,E0=c+h-g,z+h-s
            U,V=self.red(C0*v-b*E0),self.red(a*E0-C0*u)
            if any(not self.red(U-D*x) and not self.red(V-D*y) for x,y in self.S):continue
            sp=[self.red((U-D*x)*(V-D*y)) for x,y in self.S]
            if any(not s for s in sp):continue
            H=[self.red(D*D*r) for r in self.H];groups=[]
            if missing:
                F=sp[missing[0]]
                if F in H:continue
                groups.extend([[s-F] for l,s in enumerate(sp) if l in missing and s!=F])
            outer=[sp[a]-sp[b] for a,b in itertools.combinations(range(5),2)]
            outer.extend(sp[i]-self.red(D*D*h) for i in range(5) for h in self.old)
            if all(outer):groups.append(outer)
            if L is not None:
                same=sp[i]-H[L[0]]
                if same:groups.append([same])
            for l in named:
                if L is not None and l in (i,j,k):continue
                if sp[l] not in H:groups.append([sp[l]-r for r in H])
            rid=(tuple(missing),None if L is None else L)
            fresh=[i for i in range(5) if all(sp[i]!=self.red(D*D*q) for q in self.old)]
            canHigh=any(len({str(sp[i]) for i in I})==4 for I in itertools.combinations(fresh,4))
            yield rid,groups,(U,V,D),sp[missing[0]] if missing else None,canHigh
    def support(self,groups):
        if not groups:return None
        # A degree-preserved required color group makes all its possible roots
        # integral over Z_p at the chosen splitting Q(zeta)->Q_p.
        # The gcd over this residue field is only used for proof of emptiness.
        g0=None;intPossible=False
        for g in groups:
            H=nmod_poly([1],self.p);good=True
            for t in g:
                q=self.mod(t);H*=q
                if q.degree()!=self.strip_forbidden(t).degrees()[0]:good=False
            intPossible|=good
            g0=H if g0 is None else H.gcd(g0)
            if intPossible and g0.degree()==0:return set()
        allowed=None
        for group in sorted(groups,key=len):
            q=set().union(*(self.roots(g) for g in group))
            allowed=q if allowed is None else allowed&q
            if not allowed:break
        return allowed
    def run(self):
        G=[];rows=[];count=0;genHigh=0;hirows=[]
        for n in range(7):
            for M in itertools.combinations(range(6),n):
                for word,groups,uvw,F,high in self.loc(M):
                    count+=1;support=self.support(groups)
                    if support is None:
                        G.append((word,uvw,F));genHigh+=int(high)
                    elif support:
                        rows.append((word,support))
                        if high:hirows.append(support)
        cnt=Counter(h for _,s in rows for h in s)
        cand={h for h,n in cnt.items() if n+len(G)>=11}|self.exceptional
        shallow=[14,11,14,12,14,13,13,13,13,13][self.model]
        hiNeed=16-shallow;hiCount=Counter(h for S in hirows for h in S)
        highGate=None if genHigh>=hiNeed else {h for h,n in hiCount.items() if n+genHigh>=hiNeed}
        generic=None
        if len(G)>=11:
            # For each distinct generic candidate compute all 6 distances and
            # a candidate eighth hue when it has one. Color-coincidence walls
            # recover every exceptional value where generic compatibility can grow.
            generic,extra=self.generic_walls(G);cand.update(extra)
        if highGate is not None:cand=(cand&highGate)|self.exceptional
        return dict(model=self.model,chart=self.name,prime=self.p,phase=self.w,templates=count,
            shallowBound=shallow,requiredOtherSevenMarkers=hiNeed,possiblyGenericSevenMarkers=genHigh,
            genericWords=[w for w,_,_ in G],generic=generic,finiteRowCount=len(rows),
            supportThreshold=11,determinantSupports=sorted(self.exceptional),polynomials=sorted(cand,key=lambda s:(len(s),s)),
            incidence=[(w,sorted(s&cand)) for w,s in rows if s&cand])
    def generic_walls(self,G):
        H=self.H;forms=[(a,ONE) for a in H];Gguard=[]
        for _,(u,v,d),F in G:
            if F is not None:forms.append((F,self.red(d*d)))
        for (_,a,F),(_,b,J) in itertools.combinations(G,2):
            u,v,d=a;x,y,e=b
            forms.append((self.red((u*e-x*d)*(v*e-y*d)),self.red(d*d*e*e)))
        unique=[]
        for a,b in forms:
            if not any(not self.red(a*d-b*c) for c,d in unique):unique.append((a,b))
        # Parent chart's independent generic specialization has order <=11.
        # Grade the entire generic population again, using all required
        # pairwise distances and at most one eighth hue.
        def idx(a,b):return next(i for i,(c,d) in enumerate(unique) if not self.red(a*d-b*c))
        labs=[idx(a,b) for a,b in forms];off=7;sp=[]
        for _,uvw,F in G:
            if F is None:sp.append(set())
            else:sp.append({labs[off]}-set(range(7)));off+=1
        edge={}
        for i,j in itertools.combinations(range(len(G)),2):
            edge[i,j]=labs[off];off+=1
        best=0
        def dfs(sel,tail,pal):
            nonlocal best
            best=max(best,len(sel))
            for z,j in enumerate(tail):
                if len(sel)+len(tail)-z<=best:return
                new=pal|sp[j]|({edge[i,j] for i in sel}-set(range(7)))
                if len(new)<=1:dfs(sel+[j],tail[z+1:],new)
        dfs([],list(range(len(G))),set())
        assert best<11
        # Any larger configuration of generic template sites requires a new
        # equality of two different generic squared distances.
        walls=set()
        for (a,b),(c,d) in itertools.combinations(unique,2):walls.update(self.roots(self.red(a*d-b*c)))
        return dict(points=len(G),distinctGenericHues=len(unique),cap=best+6),walls
if __name__=='__main__':
    m=int(sys.argv[1]);chart=sys.argv[2];f=P/f'high-stars-{m}.json'
    packet=next((z for z in json.loads(f.read_text()) if z['chart']==chart),None) if f.exists() else None
    if packet and packet['isolatedByHighStars']:
        import runpy
        Z=runpy.run_path(str(P/'high-support.py'))['run'](m,chart)
    else:Z=Chart(m,chart).run()
    loc=P/f'seven-{m}-{chart}.json'
    loc.write_text(json.dumps(Z,separators=(',',':'))+'\n')
    print(m,chart,Z.get('source','all-template'),len(Z['polynomials']),flush=True)

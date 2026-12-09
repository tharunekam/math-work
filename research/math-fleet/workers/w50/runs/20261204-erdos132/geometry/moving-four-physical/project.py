"""One-parameter angular projection of all full four-colour centered marker boards."""
import json,sys,runpy
from itertools import combinations,product
from collections import Counter,defaultdict
from pathlib import Path
from flint import fmpz_mpoly_ctx,fmpz_poly as ZZ
P=Path(__file__).resolve().parent;low=runpy.run_path(str(P.parent/'center-four-rim/six-marked-sample.py'))
TR=low['R'];T,V,W=TR.gens();B=fmpz_mpoly_ctx.get(('t','v'));TB,VB=B.gens()
class Project:
 def __init__(self,m,name):
    self.m=m;self.name=name;self.h=low['MODELS'][m]['torsion']
    _,self.S,self.phi=next(c for c in low['charts'](low['MODELS'][m]) if c[0]==name)
    red=self.red;S=self.S;self.norm=lambda a:red(a[0]*a[1])
    self.H=[];self.dist=lambda a,b:red((a[0]-b[0])*(a[1]-b[1]))
    for i,j in combinations(range(6),2):
        d=self.dist(S[i],S[j])
        if d not in self.H:self.H.append(d)
    self.ref=(1,2,3);i,j,k=self.ref
    A=self.S[j][1]-S[i][1];B0=S[j][0]-S[i][0];U=S[k][1]-S[i][1];L=S[k][0]-S[i][0]
    self.D=red(A*L-B0*U);assert self.D;self.table=A,B0,U,L
    self.DS=[(red(self.D*a),red(self.D*b)) for a,b in S]
    self.DH=[red(self.D*self.D*d) for d in self.H]
    self.raw={};self.ids={};self.pol=[];self.rc={};self.nc={};self.forbid=set()
    guards=[self.D,*self.H,*[a-b for a,b in combinations(self.H,2)]]
    for p in guards:
        # A rational factor common to all reduced phase coefficients divides
        # this guard at every primitive embedding, even when h>2.
        co=defaultdict(dict)
        for (i,j,k),v in p.to_dict().items():co[k][i,j]=int(v)
        g=None
        for c in co.values():
            f=B.from_dict(c);g=f if g is None else g.gcd(f)
        if g:self.forbid.update(self.factors(g))
 def red(self,f):return f%self.phi
 def factors(self,q):
    k=str(q)
    if k not in self.raw:
      ids=[]
      for f,e in q.factor()[1]:
        if f==TB or f==VB:continue
        if f.leading_coefficient()<0:f=-f
        k0=str(f)
        if k0 not in self.ids:self.ids[k0]=len(self.pol);self.pol.append(f)
        ids.append(self.ids[k0])
      self.raw[k]=set(ids)
    return self.raw[k]
 def fac(self,a):
    assert a
    k=str(a)
    if k not in self.nc:
      r=a if self.h<=2 else a.resultant(self.phi,'w')
      f=B.from_dict({(i,j):int(v) for (i,j,k),v in r.to_dict().items() if not k});assert f
      self.nc[k]=self.factors(f)-self.forbid
    return self.nc[k]
 def rational(self,q):
    if q.degrees()[1]:raise ValueError('not a vertical condition')
    coeff=q.to_dict();z=ZZ([coeff.get((i,0),0) for i in range(q.degrees()[0]+1)])
    v=z.coeffs();rec=ZZ(list(reversed(v)));z=z.gcd(rec)
    return {tuple(map(int,f.coeffs())) for f,k in z.factor()[1] if f.degree()>0 and f[0]}
 def pair(self,i,j):
    k=tuple(sorted([i,j]))
    if k not in self.rc:
      a,b=self.pol[i],self.pol[j]
      if not a.degrees()[1]:q=a
      elif not b.degrees()[1]:q=b
      else:q=a.resultant(b,'v')
      assert q;self.rc[k]=self.rational(q)
    return self.rc[k]
 def word(self,inds):
    S,H=self.S,self.H;red=self.red;i,j,k=self.ref;A,B0,U,L=self.table
    a,b,c=inds;e=H[a]-H[b]+self.norm(S[j])-self.norm(S[i]);f=H[a]-H[c]+self.norm(S[k])-self.norm(S[i])
    Y=(red(e*L-f*B0),red(A*f-U*e))
    if Y in self.DS:return None
    d0=self.dist(Y,self.DS[i]);groups=[[red(d0-self.DH[a])]]
    for s in range(6):
      if s in self.ref:continue
      ds=red(self.dist(Y,self.DS[s])-d0+self.DH[a])
      groups.append([red(ds-h) for h in self.DH])
    raw=[]
    for G in groups:
      if any(not g for g in G):continue
      ids=set().union(*(self.fac(g) for g in G))
      if not ids:return None
      raw.append(ids)
    if not raw:return ('all',set())
    raw.sort(key=len);generic=set.intersection(*raw);finite=set()
    for q in raw[0]:
      a=self.pol[q]
      if not a.degrees()[1]:finite.update(self.rational(a));continue
      if q in generic:continue
      support=None
      for G in raw[1:]:
        if q in G:continue
        z=set().union(*(self.pair(q,g) for g in G))
        support=z if support is None else support&z
        if not support:break
      assert support is not None
      finite.update(support)
    return {q for q in generic if self.pol[q].degrees()[1]},finite
 def run(self):
    if len(self.H)!=8:return dict(model=self.m,chart=self.name,colors=len(self.H),status='not-full')
    universal=[];branches=defaultdict(set);fs=defaultdict(set);allid=set()
    for n,w in enumerate(product(range(8),repeat=3)):
      result=self.word(w)
      if result is None:continue
      G,F=result
      if G=='all':universal.append(n)
      else:
        for q in G:branches[q].add(n);allid.add(n)
      for h in F:fs[h].add(n)
    qmax=max([len(x) for x in branches.values()],default=0)
    cand={h for h,rows in fs.items() if len(rows)+qmax+len(universal)>=11}
    curves=list(branches);pairwalls=set()
    if len(allid)+len(universal)>=11:
      for i,j in combinations(curves,2):pairwalls.update(self.pair(i,j))
    cand.update(pairwalls)
    # Active curve words use a single marker coordinate. Having chosen one
    # curve, every other active curve must share an angular resultant factor.
    before=sorted(cand,key=lambda h:(len(h),h));fiberBounds=[]
    for h in before:
      finite=set(universal)|fs.get(h,set())
      bound=len(finite)
      for i in curves:
        compatible=set(branches[i])
        for j in curves:
          if i!=j and h in self.pair(i,j):compatible.update(branches[j])
        bound=max(bound,len(finite|compatible))
      fiberBounds.append(bound)
    cand={h for h,b in zip(before,fiberBounds) if b>=11}
    return dict(model=self.m,chart=self.name,colors=len(self.H),reference=self.ref,universal=universal,
      commonCurveMaximum=qmax,genericBound=6+len(universal)+qmax,
      positiveDimensionalCandidate=bool(len(universal)+qmax>=11),
      genericCurves=[dict(form=str(self.pol[q]),words=sorted(branches[q])) for q in curves],
      firstResultants=len(self.rc),finitePerWordSupports=len(fs),genericCrossingPolynomials=sorted(pairwalls),
      coarsePhaseBounds=[dict(h=h,wordCap=b) for h,b in zip(before,fiberBounds)],
      firstCoordinate=sorted(cand,key=lambda h:(len(h),h)))
if __name__=='__main__':
 m=int(sys.argv[1]);c=sys.argv[2];r=Project(m,c).run();f=P/f'angular-{m}-{c}.json'
 f.write_text(json.dumps(r,separators=(',',':'))+'\n')
 print(m,c,r.get('genericBound'),r.get('finitePerWordSupports'),len(r.get('firstCoordinate',[])),flush=True)

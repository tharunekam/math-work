"""Angular exceptions for preserving all distinct shallow pin-distance branches."""
import json,sys
from functools import cache
from fractions import Fraction
from math import lcm
from pathlib import Path
from flint import fmpz_mpoly_ctx,fmpz_poly as ZP
P=Path(__file__).resolve().parent
R=fmpz_mpoly_ctx.get(('t','w'));T,W=R.gens()
class Walls:
 def __init__(self,m):
    self.m=m;self.h={10:1,11:2,12:6,13:12}[m]
    self.phi=sum((int(a)*W**i for i,a in enumerate(ZP.cyclotomic(self.h))),R.constant(0))
    self.data=json.loads((P/f'descriptor-{m}.json').read_text())
    h=self.data['spokePolynomials'].copy()
    if m==12:h.extend(r['coefficients'] for r in json.loads((P/'pair-hues.json').read_text()))
    self.source=[self.clear(f) for f in h]
    self.form={};self.ids={};self.factors=[];self.edges=[];self.events=0
 def red(self,f):
    return f if self.h<=2 else f%self.phi
 @cache
 def poly(self,text):
    if not text:return R.constant(0),1
    rows=[];d=1
    for j,s in enumerate(text.split(';')):
      a,b=s.split('/');q=list(map(int,a.split(',')));den=int(b);d=lcm(d,den);rows.append((j,q,den))
    return R.from_dict({(j,k):v*(d//den) for j,q,den in rows for k,v in enumerate(q) if v}),d
 @cache
 def frac(self,text):
    lo,hi=text.split(' / ');a,b=self.poly(lo);c,d=self.poly(hi)
    return a*d,c*b
 def clear(self,f):
    rows=[self.frac(x) for x in f];out=[]
    for i,(a,_) in enumerate(rows):
      for j,(_,b) in enumerate(rows):
        if i!=j:a=self.red(a*b)
      out.append(a)
    return out
 def factors_of(self,f):
    if not f:return set()
    self.events+=1;f=self.red(f);assert f
    k=str(f)
    if k in self.form:return self.form[k]
    if self.h>2:f=f.resultant(self.phi,'w')
    a=f.to_dict();assert all(j==0 for i,j in a)
    g=ZP([a.get((i,0),0) for i in range(f.degrees()[0]+1)])
    vals=g.coeffs();z=g.gcd(ZP(list(reversed(vals))))
    out=set()
    for q,e in z.factor()[1]:
      v=tuple(map(int,q));n=len(v)-1
      if n<1 or not v[0]:continue
      if n==1:
        if abs(v[0])!=abs(v[1]):continue
      elif n%2 or v!=tuple(reversed(v)):continue
      if v not in self.ids:self.ids[v]=len(self.factors);self.factors.append(v)
      out.add(self.ids[v])
    self.form[k]=out;return out
 def walls(self,A,B):
    red=self.red
    if len(A)>len(B):A,B=B,A
    if len(A)==len(B)==2:return [red(A[0]*B[1]-A[1]*B[0])]
    if len(A)==2 and len(B)==3:
      e,d=A;c,b,a=B
      return [red(a*e*e-b*e*d+c*d*d)]
    if len(A)==len(B)==3:
      c,b,a=A;C,B1,A1=B;r=red(A1*b-a*B1);s=red(A1*c-a*C)
      if not r:return [s]
      z=red(a*s*s-b*r*s+c*r*r)
      return [z or r]
    # A constant gcd degree suffices for all specialization incidences,
    # including generic overlaps of one or more polynomial branches.
    ret=[]
    while B:
      b=B[-1];ret.append(b)
      while len(A)>=len(B):
        l=len(A)-len(B);a=A[-1];C=[red(c*b) for c in A]
        for j,q in enumerate(B):C[l+j]=red(C[l+j]-a*q)
        while C and not C[-1]:C.pop()
        A=C
      A,B=B,A
    return ret
 def event(self,i,j,guards):
    out=set()
    for f in guards:out.update(self.factors_of(f))
    if out:self.edges.append([i,j,sorted(out)])
 def run(self,i0,i1):
    if i0<0:
      branches=json.loads((P/f'shallow-guards-{self.m}.json').read_text())
      for j,a in enumerate(branches):
        f,_=self.poly(';'.join(a));self.event(-1,j,[f])
    else:
      for j in range(i0,min(i1,len(self.source))):
        A=self.source[j];self.event(j,j,[A[-1]])
        if len(A)==3:self.event(j,j,[self.red(A[1]*A[1]-4*A[0]*A[2])])
        if len(A)>3:self.event(j,j,self.walls(A,[k*a for k,a in enumerate(A) if k]))
        for i in range(j):self.event(i,j,self.walls(A,self.source[i]))
    return dict(model=self.m,range=[i0,i1],colorPolynomials=len(self.source),distinctExpressions=len(self.form),nonzeroExpressions=self.events,
      angularFactors=self.factors,exceptionalIncidences=self.edges)
if __name__=='__main__':
 m,lo,hi=map(int,sys.argv[1:]);z=Walls(m).run(lo,hi);f=P/f'shallow-walls-{m}-{lo}-{hi}.json'
 f.write_text(json.dumps(z,separators=(',',':'))+'\n')
 print(m,lo,hi,z['distinctExpressions'],len(z['angularFactors']),len(z['exceptionalIncidences']),flush=True)

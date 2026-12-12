#!/usr/bin/env python3
from phase_search import *
from sympy import nextprime
from collections import Counter
def full_palette(ps):
    g=len(ps);Q=prod(ps);w=[Q//p for p in ps];ori=[i%2 for i in range(g)]
    def points(c):
      return [(sum(w[i]*bits[i] for i in range(g)),sum(w[i]*(bits[i]^ori[i]^c) for i in range(g))) for bits in product(range(2),repeat=g)]
    A,B=points(0),points(1);assert len(set(A))==len(A) and len(set(B))==len(B) and not set(A)&set(B)
    D=Counter();pins=[]
    for x,y in A:
      ds=[(x-u)**2+(y-v)**2 for u,v in B];D.update(ds);pins.append(len(set(ds)))
    return dict(p=ps,n=len(A),K=len(D),gcd=gcd(*D),pin_min=min(pins),pin_max=max(pins),max_fiber=max(D.values()))
def main():
    data=json.load(open('phase-search-results.json'));out=[]
    for s in data['solutions']:
      p=s['ps']+s['new_ps'];d=s['d']+s['new_d'];e=s['e']+s['new_e'];v,w=wordval(p,d),wordval(p,e)
      assert norm(v)==norm(w)
      assert any((d[i]-d[j])%4 not in ((e[i]-e[j])%4,(e[j]-e[i])%4) for i in range(len(p)) for j in range(i))
      ctrl=p.copy();q=int(nextprime(p[-1]))
      while q%4!=1 or q in p:q=int(nextprime(q))
      ctrl[-1]=q
      a,b=full_palette(p),full_palette(ctrl)
      dirs={}; checked=0
      for word in product(range(4),repeat=len(p)):
        x,y=wordval(p,word)
        if x*y==0:continue
        h=gcd(x,y);x//=h;y//=h
        if x<0:x,y=-x,-y
        key=(x,y);canonical=min(word,tuple((k+2)%4 for k in word))
        assert dirs.setdefault(key,canonical)==canonical
        checked+=1
      row=dict(actual=a,control=b,witness=[v,w],D=norm(v),rank_two_word_checks=checked)
      out.append(row);print(json.dumps(row),flush=True)
    open('phase-palette-results.json','w').write(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()

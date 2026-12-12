#!/usr/bin/env python3
"""Exact finite common-phase transport search, research only."""
from itertools import product
from math import gcd,prod,lcm
from sympy import factorint,isprime
from collections import Counter
import json
V=((1,0),(0,1),(-1,0),(0,-1))
def mul(x,y):return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def conj(x):return x[0],-x[1]
def norm(x):return x[0]**2+x[1]**2
def phase(F,G):
    assert norm(F)==norm(G)>0
    r,s=mul(G,conj(F)); D=norm(F); c=gcd(r,s,D);return r//c,s//c,D//c
def wordval(ps,d):
    Q=prod(ps);return tuple(sum((Q//p)*V[k][i] for p,k in zip(ps,d)) for i in range(2))
def candidates(r,s,D,used):
    out=[]
    for k,(a,b) in enumerate(V):
        x,y=D*a-r,D*b-s
        gg=gcd(x,y)
        if gg==0:return []
        for p in factorint(gg):
            if p%4==1 and p not in used:
                assert isprime(p)
                out.append((int(p),k,int(x//p),int(y//p)))
    assert len(set(a[0] for a in out))==len(out)
    return sorted(out)
def zero_subset(C,cap=16):
    if len(C)>cap:return 'cap'
    if len(set(x[1] for x in C))<2:return None
    def sublist(L):
        v=[[(0,0)]+[mul((a,b),u) for u in V] for p,k,a,b in L]
        for choices in product(range(5),repeat=len(L)):
            x=sum(w[c][0] for w,c in zip(v,choices));y=sum(w[c][1] for w,c in zip(v,choices))
            yield (x,y),choices
    h=len(C)//2;M={}
    for xy,ch in sublist(C[:h]):
        if xy not in M or any(ch):M[xy]=ch
    for xy,ch in sublist(C[h:]):
        w=M.get((-xy[0],-xy[1]))
        if w is not None and any(w+ch):
            return [(p,k,c-1) for (p,k,a,b),c in zip(C,w+ch) if c]
    return None
def check(ps,d,e,stats,best,solutions,kind):
    F,G=wordval(ps,d),wordval(ps,e); r,s,D=phase(F,G)
    if r*s==0:return
    C=candidates(r,s,D,ps)
    stats['tested']+=1;stats['unused_prime_count_'+str(len(C))]+=1
    stats['classes_'+str(len(set(a[1] for a in C)))]+=1
    if len(C)>best.get('count',-1):best.update(count=len(C),ps=ps,d=d,e=e,phase=[r,s,D],eligible=C,kind=kind)
    Z=zero_subset(C)
    if Z=='cap':stats['cap']+=1;return
    if Z:
        p=[a[0] for a in Z];d2=[a[2] for a in Z];e2=[(a[1]+a[2])%4 for a in Z]
        F2,G2=wordval(p,d2),wordval(p,e2)
        assert phase(F2,G2)==(r,s,D)
        assert not set(p)&set(ps)
        solutions.append(dict(kind=kind,ps=ps,d=d,e=e,new_ps=p,new_d=d2,new_e=e2,phase=[r,s,D],eligible=C))
def all_exceptional(h):
    g=len(h);L=lcm(*(abs(a-b) for a in h for b in h if a!=b));M=[[0 if a==b else L//(b-a) for b in h] for a in h]
    dot=(1,0,-1,0);seen={}
    for tail in product(range(4),repeat=g-1):
      d=(0,)+tail
      if d>tuple(-k%4 for k in d):continue
      k=tuple(sum(M[i][j]*dot[(d[i]-d[j])%4] for j in range(g)) for i in range(g))
      if k in seen:yield seen[k],d
      else:seen[k]=d
def main():
    patterns=[[0,1,2],[0,1,2,3,4],[0,2,3,4,6],[0,1,3,4,6,7],[0,2,3,4,5,8],[0,2,3,5,6,8],[0,3,4,5,6,9],[0,2,3,4,5,6,8]]
    stats=Counter();best={};sol=[];rows=[]
    for h in patterns:
      E=list(all_exceptional(h)); before=stats['tested'];cnt=0
      for t in range(4,1601,4):
        if cnt>=50:break
        for q in range(5,20001,4):
          if cnt>=50:break
          ps=[q+t*i for i in h]
          if gcd(q,t)!=1 or not all(isprime(p) for p in ps):continue
          cnt+=1
          for d,e in E:check(ps,d,e,stats,best,sol,'non-Gram')
      rows.append(dict(h=h,prime_tuples=cnt,phase_tests=stats['tested']-before))
    print('Non-Gram',stats,best,'solutions',len(sol),flush=True)
    p=[p for p in range(5,4000,4) if isprime(p)]
    for g in (3,4,5,6):
      for start in range(0,min(len(p)-g,60),2):
        ps=p[start:start+g]
        for j in range(1,2**(g-1)):
          d=tuple(((j>>i)&1) for i in range(g));e=tuple(-k%4 for k in d)
          check(ps,d,e,stats,best,sol,'reflection')
    print('All',stats,best,'solutions',len(sol),flush=True)
    open('phase-search-results.json','w').write(json.dumps(dict(rows=rows,stats=stats,best=best,solutions=sol),indent=2)+'\n')
if __name__=='__main__':main()

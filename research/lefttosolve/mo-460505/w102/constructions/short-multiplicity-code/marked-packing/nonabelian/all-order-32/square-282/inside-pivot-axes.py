from collections import Counter
from pathlib import Path
from itertools import product,combinations
import numpy as np,json
V=np.array([[(n//3**i)%3 for i in range(6)]for n in range(729)],dtype=np.int16)
pw=3**np.arange(6);neg=(-V%3)@pw;canon=np.minimum(neg,np.arange(729))
T=canon[(V[:,None,:]+V[None,:,:])%3@pw].tolist()
def sec(a,b):return T[a][b],T[a][int(neg[b])]
def plane(a,b):
   return set((a,b,*sec(a,b)))
def span(a,b,c):
   return {int(canon[(s%3)@pw]) for u,v,w in product(range(3),repeat=3)if np.any((s:=u*V[a]+v*V[b]+w*V[c])%3)}
def mask(s):return sum(1<<p for p in s)
def main():
 raw=[list(map(int,s.split()))for s in Path('marked-double-hosts.tsv').read_text().splitlines()]
 orbs=json.loads(Path('four-max-orbits.json').read_text());base=list(map(int,canon[json.loads(Path('fifteen-arrays.json').read_text())[0][2]]));out=[]
 for src,orb,z in [list(map(int,s.split()))for s in Path('inside-pivot.tsv').read_text().splitlines()]:
  line=raw[src];assert line[1]==orb;H=[base[j]for j in orbs[orb][0]];P=[];L=[]
  for lab,w in zip(line[2::2],line[3::2]):
   B=[base[i]for i in range(15)if lab>>i&1];L.append(set(B)|({w}if w else set()));P.append(plane(*B)if len(B)==2 else span(*B[:3]))
  K=set(base).union(*L);group=lambda t:min(t,*sec(t,z))
  O=set().union(*(a-b for a,b in zip(P,L)));psec=set().union(*(set(sec(z,u))for u in K))
  domains=[]
  for h in H:
   fixed=set().union(*(b for b in L if h in b))-{h}
   miss=set()
   for y in K-{h}:
    q=set(sec(y,h))
    if q&psec or z in q or any(q&a and not {h,y}<=b for a,b in zip(P,L)):miss.add(y)
   assert len(miss)<=1 and not fixed&miss
   opts=list(miss)if miss else [0]+sorted(K-({h}|fixed))
   cur=[]
   for u in opts:
    qs=set().union(*(set(sec(h,y))for y in K-{h,u}));cur.append((u,mask({group(s) for s in qs})))
   domains.append(cur)
  start=mask({group(s)for s in O});best=1000;valid=0
  for Q in product(*domains):
   ms=[v for v,_ in Q]
   if any((ms[i]==H[j])!=(ms[j]==H[i])for i,j in combinations(range(4),2)):continue
   if any(len([1 for b in L if y in b])+sum(y!=ms[i] and not any({H[i],y}<=b for b in L)for i in range(4))>3 for y in set(base)-set(H)):continue
   a=start
   for _,b in Q:a|=b
   best=min(best,a.bit_count());valid+=1
  assert valid>0;out.append([src,orb,z,valid,best])
 print('min blocked axes',Counter(r[4] for r in out));print('pass 84',sum(v<=84 for _,_,_,_,v in out))
 Path('inside-pivot-axes.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()

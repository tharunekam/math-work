import json
from itertools import combinations,product
from collections import Counter
from functools import cache
from pathlib import Path
D=7
def coords(x):return tuple(x//3**i%3 for i in range(D))
def num(v):return sum(x*3**i for i,x in enumerate(v))
@cache
def neg(x):return num(tuple(-a%3 for a in coords(x)))
@cache
def add(x,y):return num(tuple((a+b)%3 for a,b in zip(coords(x),coords(y))))
def canon(x):return min(x,neg(x))
@cache
def sec(x,y):return (canon(add(x,y)),canon(add(x,neg(y))))
@cache
def fourth(x,y,z):return sorted({canon(add(add(x,b),c)) for b,c in product([y,neg(y)],[z,neg(z)])})
def test(x,blocks):
 values=set(x)|set().union(*map(set,blocks))
 if any(z in values for j,k in combinations(values,2) for z in sec(j,k)):return 0
 own={};known=set()
 for i,b in enumerate(blocks):
  if len(set(b))!=4:return 0
  for j,k in combinations(b,2):
   known.add(tuple(sorted((j,k))))
   for z in sec(j,k):
    if z in own and own[z]!=i:return 1
    own[z]=i
 for h in x[:5]:
  for j in values-{h}:
   if tuple(sorted((h,j))) in known:continue
   for z in sec(h,j):
    if z in own and own[z]!=h+3000:return 2
    own[z]=h+3000
 return 3
def solve():
 ll=json.loads(Path('layouts.json').read_text()); cnt=Counter();out=[]
 for line in Path('exact-partials.txt').read_text().splitlines():
  i,w,d,*x=map(int,line.split());B=[[x[j]for j in b] for b in ll[i]['positive_pairs']]
  assert all(len(b) in (3,4) for b in B)
  ks=[i for i,b in enumerate(B)if len(b)==3]
  for v in product(*(fourth(*B[i])for i in ks)):
   C=[b.copy()for b in B]
   for h,z in zip(ks,v):C[h].append(z)
   a=test(x,C);cnt[a]+=1
   if a==3:out.append(dict(shape=i,word=w,marks=x,spares=v,blocks=C))
 print(cnt,len(out));Path('complete-double-hosts.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':solve()

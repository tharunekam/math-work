"""Encode the two finite witnesses and exact proper divisors into Lean table literals."""
from pathlib import Path
import json,math,sys
from collections import Counter
p=Path(sys.argv[1])
r=json.loads((p/'closed-zero-roots.json').read_text())
roots={str(v['id']):(v['root']['level'],v['root']['b'],v['root']['D'],','.join(v['root']['X'])) for v in r}
def key(s):return '/'.join(map(str,[s['l'],s['b'],s['D'],*s['X']]))
def state(k):
 a=k.split('/');return dict(l=int(a[0]),b=int(a[1]),D=a[2],X=a[3:])
def prime_small():
 sieve=bytearray([1])*100001;sieve[:2]=b'\0\0'
 for k in range(2,317):
  if sieve[k]:sieve[k*k::k]=b'\0'*((100000-k*k)//k+1)
 return [j for j in range(len(sieve)) if sieve[j]]
smalls=prime_small()
def proper(n):
 for d in smalls:
  if n%d==0 and d<n:return d
  if d*d>n:raise ValueError(f"unexpected prime {n}")
 from sympy import factorint
 ds=factorint(n)
 for d in ds:
  if 1<d<n and n%d==0:return int(d)
 raise ValueError(f"no factor for {n}")
allrows=[];mk={}
for tag in ['zero']:
 j=json.loads((p/f'{tag}-composites.json').read_text()); w=json.loads((p/f'{tag}.prices.json').read_text())
 assert len(w)==len(j['witnesses'])
 for row,ds in zip(w,j['witnesses']):
  assert key(row['state'])==key(ds['state']);row['needs']=list(map(int,ds['needs']))
  mk[key(row['state'])]=row
allKeys=set(mk);allKeys.update(k for r in mk.values() for k in r['children'])
raw=list(sorted({n for r in mk.values() for n in r['needs']}))
divs={n:proper(n) for n in raw};assert all(1<d<n and n%d==0 for n,d in divs.items())
# Reuse the most frequent proper divisor when a number supports several already selected divisors.
freq=Counter(divs.values()); choices=sorted(freq,key=lambda d:(-freq[d],d));sets={}
for r in mk.values():
 demands=r['needs']
 seen=set();ds=[]
 for d in choices:
  left=[k for k in demands if k not in seen and 1<d<k and k%d==0]
  if left:ds.append(d);seen.update(left)
  if len(seen)==len(demands):break
 assert set(demands)==seen
 sets[key(r['state'])]=ds
def nat(x):
 x=int(x);v=[];assert x>=0
 while x>=128:v.append(x%128+128);x//=128
 v.append(x);return bytes(v)
factor_index={v:i for i,v in enumerate(sorted({int(x) for k in allKeys for x in state(k)['X']}))}
div_index={v:i for i,v in enumerate(choices)}
ordered={};rows=[];rootids={}
def pack(k):
 if k in ordered:return ordered[k]
 st=state(k); r=mk.get(k); D=int(st['D']);x=list(map(int,st['X']))
 assert D>0 and D&(D-1)==0 and len(set(x))==len(x) and max(x)==st['b']
 e=D.bit_length()-1;parts=[st['l'],e,len(x),*[factor_index[f] for f in x]]
 child=[];prices=[]
 if r:
  child=[pack(c) for c in r['children']]
  M=int(r['scale']);assert M>0 and M&(M-1)==0
  H=int(r['H']);floor=(2*M+H-2)//(H-1);a=[int(v)-floor for v in r['a']]
  assert len(a)==len(x) and min(a)>=0
  ds=sets[k]
  prices=[int(r['z']),H,int(r['e']),M.bit_length()-1,*a,len(ds),*[div_index[d] for d in ds],len(child),*child]
 else:
  assert D>=6*math.prod(x)
  prices=[0]
 parts+=prices;data=b''.join(nat(n) for n in parts);code=int.from_bytes(data,'little')
 i=len(rows);rows.append(hex(code));ordered[k]=i
 return i
for tag,(l,b,D,X) in roots.items():rootids[tag]=pack('/'.join([str(l),str(b),D,*X.split(',')]))
assert len(rows)==2926 and sum(len(r['children']) for r in mk.values())==2922
out=dict(rows=rows,factors=list(factor_index),divisors=choices,roots=rootids,distinct_composites=len(raw),priced=len(mk),terminals=len(rows)-len(mk),edges=2922,longest_hex_characters=max(len(s) for s in rows),data_bytes=sum(map(len,rows))+len(rows))
(p/'joint-table.json').write_text(json.dumps(out)+'\n')
print({k:v for k,v in out.items() if k not in {'rows','factors','divisors'}},len(choices),len(factor_index))

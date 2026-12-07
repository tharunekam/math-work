"""Regenerate independent cutoff checks from the exact predecessor blob.
Save blob 8266e03f28a2949711abaa68d4ebdd32707311ab as triple_caps.json.
Build g++ -O3 triple_screen.cpp -lgmpxx -lgmp -o triple_screen.
Run python replay_triple_caps.py (Python 3.11+).
"""
import sys,json,subprocess
from itertools import combinations
from math import prod
from hashlib import sha256
from functools import lru_cache
from pathlib import Path
sys.set_int_max_str_digits(0)
@lru_cache(None)
def luc(n):
 a,b=2,1
 for _ in range(n):a,b=b,a+b
 return a
@lru_cache(None)
def primitive(S,m):
 N=D=1
 for i in range(4):
  for t in combinations(S,i):
   if (3-i)%2:D*=luc(m*prod(t))
   else:N*=luc(m*prod(t))
 q,r=divmod(N,D);assert r==0;return q
old=Path('triple_caps.json').read_bytes()
assert sha256(old).hexdigest()=='4bca510607674fabd3251d1c6c0e39f3869df5f0f9a878d8d8ceecbe86cceff6'
A={(tuple(r['S']),r['m']):r for r in json.loads(old)}
raw=Path('triple-target-caps.json').read_bytes()
assert sha256(raw).hexdigest()=='3eebfa2e5eea2167cfdf161307f3c942d24ef40e36246e4e6bccabb0f0b89311'
rows=json.loads(raw);inp=[];expected=[[],[]]
for r in rows:
 S=tuple(r['S']);m=r['m'];a=A[S,m];h=2*m*prod(S)
 N=primitive(S,1)
 if m==3:N,rem=divmod(primitive(S,3),N);assert rem==0
 assert sha256(N.to_bytes((N.bit_length()+7)//8,'big')).hexdigest()==a['quotient_sha256']
 assert a['new']==r['old']==r['new']+1
 start,end=r['screen_b'][4:6]
 assert a['tail']==h*start+1 and r['tail']==h*(end+1)+1
 C=sorted(a['quotient_hits']);assert C==r['old_candidates'] and len(C)==len(set(C))
 assert all(N%p==0 and p%h==1 and p%5 in (1,4) and p<a['tail'] for p in C)
 assert not r['new_hits'] and r['screen_a'][7]==r['screen_b'][7]==0
 T=r['tail'];assert prod(C)*T**(r['old']-len(C))>N
 assert prod(C)*T**(r['new']-len(C))<=N
 inp.append(' '.join(map(str,[*S,m,start,end,N])))
 for i,k in enumerate(('screen_a','screen_b')):expected[i].append(r[k])
data='\n'.join(inp)+'\n'
for i,cmd in enumerate((['./triple_screen'],['./triple_screen','raw'])):
 output=subprocess.check_output(cmd,input=data,text=True)
 got=[list(map(int,l.split())) for l in output.splitlines()]
 assert got==expected[i]
 print('PASS',i,len(got),sum(r[6] for r in got))

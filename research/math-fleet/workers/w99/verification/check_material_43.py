"""Materialize Lean's seed index, packed rows and RowData.valid from the final source file alone."""
from functools import lru_cache
from math import gcd
from pathlib import Path
from hashlib import sha256
import re,json,sys
f=Path(sys.argv[1]);dst=Path(sys.argv[2]);s=f.read_text();P=2305567963945518424753102147331756070
small=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)
# Parsed from the actual Lean declaration, independently of the JSON used by the encoder.
lookup=s[s.index('def extraJump '):s.index('def findHint (p : Nat)')];extra=dict((int(n),int(k)) for n,k in re.findall(r'if p == (\d+) then some (\d+)',lookup));assert extra
@lru_cache(maxsize=None)
def hint(n):
 for r in small:
  if r<n and n%r==0:return r
 if n in (1,2,3,5) or all(pow(x,n-1,n)==1 for x in (2,3,5)):return 0
 a=b=2
 for t in range(512):
  a=(a*a+1)%n;b=(b*b+1)%n;b=(b*b+1)%n;d=gcd(abs(a-b),n)
  if d!=1:return d if d<n and d<2**40 else None
 return None
def good(n,d):return 1<d<n and n%d==0
def word(v,fuel):
 out=0
 for ix in range(fuel):
  b=v&255;v>>=8;out+=(b&127)<<(7*ix)
  if b<128:return out,v
 return out,v
lits={int(p):int(x,16) for p,x in re.findall(r'^def v(\d+) : Nat := 0x([0-9a-f]+)$',s,re.M)};rowspec={int(i):(int(n),int(v)) for i,n,v in re.findall(r'^def q(\d+) : List Nat := eval% seedRows (\d+) 0 v(\d+) \[\]$',s,re.M)};assert set(lits)==set(rowspec)
if 'def findHint (p : Nat) := baseHint p' not in s:raise ValueError('unexpected explicit probable-prime exception map')
def decode(v,count):
 rows=[];last=0
 for _ in range(count):
  u,v=word(v,32);w=u//8 if last==0 else last+2*(u//8);last=w;k=u%8+1
  if k==8:inc,v=word(v,3);k=inc+8
  y=[]
  for e in range(1,k+1):
   p=(w<<e)-1;a=hint(p)
   if a is None:a,v=word(v,12)
   y.append((p,a))
  rows.append((w,k,y))
 return rows,v
ps=[];ordered=[]
for i,(n,v) in rowspec.items():
 rr,left=decode(lits[v],n);assert left==0,('unconsumed page bytes',i)
 for w,k,ys in rr:
  ps.extend(p for p,a in ys if a==0)
 ordered+= [(i,w,k,ys) for w,k,ys in rr]
ps.sort();assert len(ps)==len(set(ps));assert all(a<b for a,b in zip(ps,ps[1:]));jidx={};jumpsteps=0;oddcount=0
pages=[tuple(map(int,row)) for row in re.findall(r'^def j(\d+) : JumpBook.Page := ⟨eval% tree ps (\d+) (\d+) (\d+),',s,re.M)];assert len(pages)>0 and pages[0][2]==0 and pages[-1][3]==len(ps);assert all(a[3]==b[2] for a,b in zip(pages,pages[1:]));jbound=re.search(r'^def jumps : JumpBook.Index := ([^\n]+)',s,re.M).group(1);pivots=set(map(int,re.findall(r'\.fork (\d+) ',jbound)));assert pivots==set(ps[x[2]] for x in pages[1:]);assert [int(x) for x in re.findall(r'\.leaf j(\d+)',jbound)]==list(range(len(pages)))
def tree(depth,l,r):
 global jumpsteps
 if not depth or l>=r:return
 m=(l+r)//2;p=ps[m];factors=[]
 for j in range(1,31):
  n=2*j*p-1;g=gcd(n,P);factor=g if good(n,g) and g<2**48 else extra.get(n,hint(n) or 0)
  if not good(n,factor):break
  factors.append(factor)
 packed=sum(x<<(48*i) for i,x in enumerate(factors));
 for i in range(len(factors)):
  assert good(2*(i+1)*p-1,packed%(2**48));packed//=2**48;jumpsteps+=1
 assert not packed;jidx[p]=len(factors)+1;tree(depth-1,l,m);tree(depth-1,m+1,r)
for _,d,l,r in pages:tree(d,l,r)
assert len(jidx)==len(ps);cells=0;packed_hits=0;rowfirst={};prev=0
for i,w,k,ys in ordered:
 assert prev<w,(prev,w);prev=w;rowfirst.setdefault(i,w)
 cert=0;hits=[]
 for e,(p,d) in enumerate(ys):
  cert+=d<<(40*e)
  if d==0:hits.insert(0,32*p+jidx.get(p,1)-1)
 hpr={z//32 for z in hits};assert all(z%32+1==jidx.get(z//32,1) for z in hits);packed_hits+=len(hits);b=2*w
 for _ in range(k):
  p=b-1;d=cert%2**40;assert good(p,d) or p in hpr,('RowData.valid',i,w,p,d);cert//=2**40;b*=2;cells+=1
 assert cert==0
rdix=re.search(r'^def ix : Index := ([^\n]+)',s,re.M).group(1);assert set(map(int,re.findall(r'\.fork (\d+) ',rdix)))=={rowfirst[i] for i in list(rowfirst)[1:]};assert list(map(int,re.findall(r'\.leaf a(\d+)',rdix)))==list(rowspec)
out={'source_sha256':sha256(s.encode()).hexdigest(),'source_only':True,'valid_pages':len(rowspec),'valid_rows':len(ordered),'valid_cells':cells,'packed_hit_codes':packed_hits,'verified_jump_keys':len(ps),'verified_packed_jump_composite_divisors':jumpsteps,'verified_extra_jump_entries':len(extra),'verdict':'all source-materialized RowData.valid predicates and JumpBook tests returned true'};dst.write_text(json.dumps(out,indent=2)+'\n');print(out)

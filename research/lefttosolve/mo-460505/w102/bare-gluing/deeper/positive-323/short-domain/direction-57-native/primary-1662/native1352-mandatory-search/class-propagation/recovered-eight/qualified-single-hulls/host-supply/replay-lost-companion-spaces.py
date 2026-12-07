"""Verify, in actual coordinates, every geometry lost to the combined short-pair and compulsory-host test."""
import argparse,base64,bisect,collections,functools,hashlib,itertools,json,mmap,struct,zlib
from pathlib import Path
N=2187
def sha(b):return hashlib.sha256(b).hexdigest()
def add(a,b):return sum(((a//p+b//p)%3)*p for p in (1,3,9,27,81,243,729))
inv=[add(x,x) for x in range(N)];dirs=[min(x,inv[x]) for x in range(N)];axes=[x for x in range(1,N) if x==dirs[x]]
def main():
 p=argparse.ArgumentParser(description=__doc__)
 for n in ('baseline','tested','signed','proof','receipt'):p.add_argument(n,type=Path)
 a=p.parse_args();gaps={}
 def geometries(p):
  return {tuple(sorted(axes[j] for j in v)) for v in struct.iter_unpack('<13H',p.read_bytes())}
 before=geometries(a.baseline/'allowed.u16');after=geometries(a.tested/'allowed.u16')
 assert after<=before;lost=sorted(before-after)
 mask=(a.baseline/'input.bin').read_bytes();assert mask==(a.tested/'input.bin').read_bytes()
 originals=dict(tuple(map(int,l.split())) for l in a.signed.read_bytes().splitlines())
 stream=a.proof.open('rb');mem=mmap.mmap(stream.fileno(),0,access=mmap.ACCESS_READ)
 assert sha(mem)=='2cd33bf6a88684d0b4dd33b18b0fc036049ef69430795d1d2af4ac45f65de0de'
 roster={};start=0
 while start<len(mem):
  s,n=struct.unpack_from('<II',mem,start);assert s%N==0;start+=8;roster[s//N]=(start,n);start+=n*12
 assert start==len(mem)
 def forb(s,k):
  if s not in roster:return False
  off,n=roster[s];lo=0;hi=n
  while lo<hi:
   mid=(lo+hi)//2
   if struct.unpack_from('<I',mem,off+12*mid)[0]<k:lo=mid+1
   else:hi=mid
  return lo<n and struct.unpack_from('<I',mem,off+12*lo)[0]==k
 def literal(d,t):
  return originals.get(d,t)==t and not mask[(N*d+t)//8]&(1<<((N*d+t)%8))
 bank=collections.defaultdict(dict)
 for line in (a.baseline/'rows.tsv').read_bytes().splitlines():
  m,i,*xy=map(int,line.split());ds=frozenset(xy[::2]);short={x for x,t in zip(xy[::2],xy[1::2]) if t==0}
  bank[m].setdefault(ds,set()).update(short)
 assert len(bank)==36
 summary=collections.Counter();details=[]
 for host in lost:
  hs=frozenset(host);assert len(hs)==13
  lines={tuple(sorted({x,y,dirs[add(x,y)],dirs[add(x,inv[y])]})) for x,y in itertools.combinations(host,2)}
  assert len(lines)==13 and all(set(l)<=hs for l in lines)
  banned_short={tuple(sorted((x,y))) for x,y in itertools.combinations(host,2) if forb(x,y*N) or forb(y,x*N)}
  options=[];cover={}
  for line in sorted(lines):
   for hole in line:
    triple=tuple(x for x in line if x!=hole);allowed={}
    for t in (hole,inv[hole]):
     if all(literal(x,t) for x in triple):
      k=N*min(triple)+t;allowed[t]={s for s in host if forb(s,k)}
    if allowed:cover[triple]=allowed
  local=0;nopair=0;final=0;conditional_marks=None
  for four in itertools.combinations(host,4):
   short=set(four)
   if not all(literal(s,0) for s in short) or any(len(short.intersection(line))>=3 for line in lines):continue
   conflict=any(pair in banned_short for pair in itertools.combinations(four,2))
   rest=hs-short
   # Enumerate all exact three-block covers, pivoting on the smallest as-yet uncovered point.
   def partitions(left):
    if not left:yield ();return
    pivot=min(left)
    for triple in cover:
     if pivot in triple and set(triple)<=left:
      for tail in partitions(left-set(triple)):yield (triple,)+tail
   for blocks in partitions(rest):
    # Each local line must meet an arm of a different selected long support.
    if any(all(set(t)<=set(line) or not set(t).intersection(line) for t in blocks) for line in lines):continue
    n=1
    for triple in blocks:n*=len(cover[triple])
    local+=n
    if conflict:continue
    nvalid=1
    for triple in blocks:nvalid*=sum(not(short&bad) for bad in cover[triple].values())
    if not nvalid:continue
    nopair+=nvalid
    if conditional_marks is None:
     conditional_marks={}
     for m,choices in bank.items():
      common=set()
      for native,canshort in choices.items():
       inter=hs&native
       if not inter:break
       assert hs!=native
       if len(inter)==1:common.update(inter&canshort)
      else:conditional_marks[m]=common
    final+=nvalid*int(all(short&possible for possible in conditional_marks.values()))
  assert local>0 and final==0,(host,local,nopair,final)
  summary['previous_local_models']+=local;summary['residual_after_pairs']+=nopair
  summary['direct' if nopair==0 else 'native_mark']+=1
  details.append([list(host),local,nopair])
 result=dict(condition='native 7#1352',baseline_spaces=len(before),surviving_spaces=len(after),provably_lost=len(lost),totals=dict(summary),records=details,prior_signed_sha256=sha(mask),proofs_sha256=sha(mem))
 a.receipt.write_text(json.dumps(result,separators=(',',':'))+'\n');print(len(lost),dict(summary))
if __name__=='__main__':main()

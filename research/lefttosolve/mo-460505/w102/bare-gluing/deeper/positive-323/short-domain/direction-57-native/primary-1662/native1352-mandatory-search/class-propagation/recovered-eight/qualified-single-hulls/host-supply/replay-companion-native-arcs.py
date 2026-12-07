"""Independent scalar reconstruction of every expired signed choice across an entire compulsory native domain."""
import argparse,base64,collections,functools,hashlib,itertools,json,mmap,struct,zlib
from pathlib import Path
N=2187
def read(p):return json.loads(p.read_bytes())
def dec(s):return zlib.decompress(base64.b64decode(s))
def sha(b):return hashlib.sha256(b).hexdigest()
@functools.lru_cache(maxsize=150000)
def plus(a,b):return sum(p*((a//p+b//p)%3) for p in (1,3,9,27,81,243,729))
opp=[plus(x,x) for x in range(N)];canon=[min(x,opp[x]) for x in range(N)]
@functools.lru_cache(maxsize=None)
def arms(k):
 d,t=divmod(k,N);return tuple(sorted({d,canon[plus(d,t)],canon[plus(d,opp[t])]}))
def normalized(d,t):return N*min(arms(N*d+t))+t
def main():
 p=argparse.ArgumentParser(description=__doc__)
 for x in ('geometry','bank','baseline','directory','out'):p.add_argument(x,type=Path)
 a=p.parse_args();h=a.geometry/'host-supply';st=h/'global-short';meta=read(a.baseline);mask=dec(meta['bitmask_zlib_base64']);members=dec(meta['native_zlib_base64'])
 assert sha(mask)==meta['bitmask_sha256'] and sha(members)==meta['native_sha256'];assert len(mask)==(N*N+7)//8
 failures=[tuple(map(int,line.split())) for line in (a.directory/'unsupported.tsv').read_bytes().splitlines()]
 assert len({k for k,m,n in failures})==len(failures);affected={m for k,m,n in failures};orig=a.bank.read_bytes();assert sha(orig)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
 graph=collections.defaultdict(set);sources={}
 for label,path in [('old_unique',h/'exact/single-space-implications.json'),('new_unique',st/'host-supply/single-space-implications.json')]:
  doc=read(path);b=dec(doc['implication_pairs_LE32_zlib_base64']);assert sha(b)==doc['implication_pairs_LE32_sha256'];sources[label]=sha(b)
  for x,y in struct.iter_unpack('<II',b):graph[x].add(y)
 for x,ys in read(st/'translated-intersections.json')['additional_implications_for_unexcluded_shorts'].items():graph[int(x)].update(ys)
 for label,f,fmt in [('wing-short','raw_records_base64','<IB9H'),('wing-long','records_base64','<IIB4HB')]:
  d=read(a.geometry/(label+'.json'));b=base64.b64decode(d[f]);assert sha(b)==d['raw_sha256'];sources[label]=sha(b)
  for r in struct.iter_unpack(fmt,b):graph[r[0]].update([r[1]] if label=='wing-long' else [N*z for z in r[6:10]])
 def close(rs):
  seen=set(rs);q=list(seen)
  while q:
   for y in graph.get(q.pop(),()):
    if y not in seen:seen.add(y);q.append(y)
  return seen
 fixed=close({normalized(*map(int,l.split())) for l in (a.geometry/'known.tsv').read_bytes().splitlines()})
 bymark=collections.defaultdict(dict)
 for m,i,*v in struct.iter_unpack('<BH26H',orig):
  ix=m*8192+i
  if m not in affected or not (members[ix//8]>>(ix%8))&1:continue
  exact=dict(zip(v[::2],v[1::2]));own={normalized(d,t) for d,t in exact.items()};confirmed=fixed|close(own);values=collections.defaultdict(set);shorts=[]
  for k in confirmed:
   for d in arms(k):values[d].add(k)
   if k%N==0:shorts.append(k//N)
  col={}
  for x,y in itertools.combinations(sorted(shorts),2):
   for z in (canon[plus(x,y)],canon[plus(x,opp[y])]):col[z]=(x,y)
  bymark[m][i]=(exact,own,confirmed,values,col)
 path=st/'short-companions/proofs.bin';stream=path.open('rb');sdata=mmap.mmap(stream.fileno(),0,access=mmap.ACCESS_READ);registry=read(st/'short-companions/complete.json');assert sha(sdata)==registry['source_witness_bytes_sha256']
 offsets={};pos=0
 for s,n,*rest in registry['root_counts']:
  assert struct.unpack_from('<II',sdata,pos)==(s,n);pos+=8;offsets[s]=(pos,n);pos+=12*n
 assert pos==len(sdata)
 gains=read(st/'all-positive-23839.json');b=dec(gains['positive_sites_zlib_base64']);assert sha(b)==gains['positive_sites_sha256'];gain={int(s):set(v) for s,v in json.loads(b).items()};F=(a.geometry/'physical-1352-saturated.u8').read_bytes();assert sha(F)==gains['physical_sha256']
 @functools.lru_cache(maxsize=100000)
 def incompatible(s,k):
  if s not in offsets:return None
  offset,n=offsets[s];lo,hi=0,n
  while lo<hi:
   mid=(lo+hi)//2;val=struct.unpack_from('<I',sdata,offset+12*mid)[0]
   if val<k:lo=mid+1
   else:hi=mid
  if lo==n:return None
  v,m,x,y,z=struct.unpack_from('<I4H',sdata,offset+12*lo)
  if v!=k:return None
  assert N*m+x in gain[s] and (F[N*m+y]==1 or N*m+y in gain[s]) and F[N*m+z]==2
  assert len({x,y,z})==3 and k%N==plus(x,plus(y,z))
  assert k//N==min(canon[plus(a,opp[b])] for a,b in ((x,y),(x,z),(y,z)))
  return [s,k,m,x,y,z]
 def arithmetic(u,row):
  exact,own,demanded,values,col=row;d,t=divmod(u,N)
  for e in arms(u):
   for k in values.get(e,()):
    if k%N!=t:return ['different_totals',u,k,e]
  if t:
   hole=canon[t]
   if exact.get(hole,0)!=0 and u not in own:return ['unique_vector',u,hole,exact[hole]]
  elif d in col:return ['three_collinear_shorts',u,*col[d]]
 def binary(u,row):
  for v in sorted(row[2]):
   for s,k in ((u,v),(v,u)):
    if s%N==0:
     found=incompatible(s,k)
     if found:return ['physical_companion',u,v,*found]
 proof=[];hist=collections.Counter();need_pair=0;need_extra=0;shorts=0
 for k,m,n in failures:
  order=[k,*sorted(close({k})-{k}-fixed)];alts=[];required=False;horn=False;assert n==len(bymark[m])
  assert min(arms(k))==k//N and not (mask[k//8]>>(k%8))&1
  for i,row in sorted(bymark[m].items()):
   reason=next((r for u in order if (r:=arithmetic(u,row)) is not None),None)
   if reason is None:
    required=True;reason=next((r for u in order if (r:=binary(u,row)) is not None),None)
   assert reason is not None,(k,m,i)
   if not arithmetic(k,row) and not binary(k,row):horn=True
   alts.append([i,reason]);hist[reason[0]]+=1
  proof.append([k,m,alts]);need_pair+=required;need_extra+=horn;shorts+=k%N==0
 data=json.dumps(proof,separators=(',',':')).encode();out=dict(scope='Original native 7#1352, no secondary native selection',frozen_signed=sha(mask),frozen_native=sha(members),complete_domains_exhausted=len(failures),signed_short_hypotheses=shorts,unique_original_model_comparisons=sum(hist.values()),kinds_of_row_certificates=dict(hist),signed_roots_requiring_physical_companions_beyond_geometry=need_pair,signed_roots_requiring_additional_Horn_values_beyond_candidate_alone=need_extra,positive_signed_edge_sources=sources,companion_geometry_sha256=sha(sdata),by_mark={m:sum(rm==m for _,rm,_ in failures) for m in sorted(affected)},signed_keys=sorted(k for k,m,n in failures),proofs_sha256=sha(data),proofs_zlib_base64=base64.b64encode(zlib.compress(data,9)).decode())
 a.out.write_text(json.dumps(out,separators=(',',':'))+'\n');print(len(failures),shorts,sum(hist.values()),dict(hist),need_pair,need_extra,sha(data))
if __name__=='__main__':main()

"""Verify every retired pair of signed native planes in their physical coordinates and project exhausted native carriers."""
import argparse,base64,collections,functools,hashlib,itertools,json,mmap,struct,zlib
from pathlib import Path
N=2187
def doc(p):return json.loads(p.read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
def raw(s):return zlib.decompress(base64.b64decode(s))
def packed(b):return base64.b64encode(zlib.compress(b,9)).decode()
def test(b,i):return bool(b[i>>3]&(1<<(i%8)))
@functools.lru_cache(maxsize=220000)
def add(a,b):return sum(((a//p+b//p)%3)*p for p in (1,3,9,27,81,243,729))
opp=[add(x,x) for x in range(N)];rep=[min(x,opp[x]) for x in range(N)]
@functools.lru_cache(maxsize=None)
def arms(k):
 d,t=divmod(k,N);return frozenset((rep[d],rep[add(d,t)],rep[add(d,opp[t])]))
def key(d,t):return N*min(arms(N*d+t))+t
def main():
 p=argparse.ArgumentParser(description=__doc__)
 for a in ('geometry','bank','baseline','directory','output'):p.add_argument(a,type=Path)
 a=p.parse_args();h=a.geometry/'host-supply';s=h/'global-short';base=doc(a.baseline)
 bits=bytearray(raw(base['native_zlib_base64']));mask=bytearray(raw(base['bitmask_zlib_base64']))
 assert sha(bits)==base['native_sha256'] and sha(mask)==base['bitmask_sha256']
 rows={};bymark=collections.defaultdict(set);owners=collections.defaultdict(lambda:collections.defaultdict(set));G=collections.defaultdict(set)
 for j in [doc(h/'exact/single-space-implications.json'),doc(s/'host-supply/single-space-implications.json')]:
  buf=raw(j['implication_pairs_LE32_zlib_base64']);assert sha(buf)==j['implication_pairs_LE32_sha256']
  for x,y in struct.iter_unpack('<II',buf):G[x].add(y)
 for x,ys in doc(s/'translated-intersections.json')['additional_implications_for_unexcluded_shorts'].items():G[int(x)].update(ys)
 for fn,field,fmt in [('wing-short','raw_records_base64','<IB9H'),('wing-long','records_base64','<IIB4HB')]:
  j=doc(a.geometry/(fn+'.json'));buf=base64.b64decode(j[field]);assert sha(buf)==j['raw_sha256']
  for r in struct.iter_unpack(fmt,buf):G[r[0]].update([r[1]] if fn=='wing-long' else [d*N for d in r[6:10]])
 def close(xs):
  q=list(xs);v=set(q)
  while q:
   for y in G.get(q.pop(),()):
    if y not in v:v.add(y);q.append(y)
  return v
 fixed=close({key(*map(int,l.split())) for l in (a.geometry/'known.tsv').read_bytes().splitlines()})
 data=a.bank.read_bytes();assert sha(data)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
 for m,i,*v in struct.iter_unpack('<BH26H',data):
  ix=m*8192+i
  if not test(bits,ix):continue
  table=dict(zip(v[::2],v[1::2]));own={key(d,t) for d,t in table.items()};full=close(own)|fixed
  rows[ix]=(table,own,full);bymark[m].add(ix)
  for k in own:owners[k][m].add(ix)
 assert len(rows)==base['native_remaining']
 path=s/'short-companions/proofs.bin';stream=path.open('rb');mem=mmap.mmap(stream.fileno(),0,access=mmap.ACCESS_READ)
 assert sha(mem)=='2cd33bf6a88684d0b4dd33b18b0fc036049ef69430795d1d2af4ac45f65de0de'
 F=(a.geometry/'physical-1352-saturated.u8').read_bytes();gains=doc(s/'all-positive-23839.json')
 assert sha(F)==gains['physical_sha256'];temp=raw(gains['positive_sites_zlib_base64']);assert sha(temp)==gains['positive_sites_sha256']
 gains={int(k):set(v) for k,v in json.loads(temp).items()};pos=0;index={}
 while pos<len(mem):
  s0,n=struct.unpack_from('<II',mem,pos);pos+=8;index[s0]=(pos,n);pos+=12*n
 @functools.lru_cache(maxsize=150000)
 def physical(s0,k):
  if s0 not in index:return
  off,n=index[s0];lo=0;hi=n
  while lo<hi:
   mid=(lo+hi)//2
   if struct.unpack_from('<I',mem,off+12*mid)[0]<k:lo=mid+1
   else:hi=mid
  if lo==n:return
  v,m,x,y,z=struct.unpack_from('<I4H',mem,off+12*lo)
  if v!=k:return
  assert N*m+x in gains[s0] and (F[N*m+y]==1 or N*m+y in gains[s0]) and F[N*m+z]==2
  assert k%N==add(x,add(y,z)) and k//N==min(rep[add(x,opp[y])],rep[add(y,opp[z])],rep[add(x,opp[z])])
  return [s0,k,m,x,y,z]
 def conflict(A,B):
  ta,aa,ca=rows[A];tb,bb,cb=rows[B];I=sorted(ta.keys()&tb.keys());same=ta==tb
  if not same and (len(I)>1 or any(ta[j] or tb[j] for j in I)):return ['different_vector_planes',I]
  u=ca|cb;seen={}
  for k in sorted(u):
   for d in arms(k):
    if d in seen and seen[d]!=k:return ['different_totals',d,k,seen[d]]
    seen[d]=k
  for k in sorted(u):
   if k%N:
    hole=rep[k%N]
    for ix,tx,own in ((A,ta,aa),(B,tb,bb)):
     if tx.get(hole,0) and k not in own:return ['nonshort_intersection',ix,k,hole,tx[hole]]
  shorts=sorted(k//N for k in u if k%N==0);look=set(shorts)
  for x,y in itertools.combinations(shorts,2):
   for z in (rep[add(x,y)],rep[add(x,opp[y])]):
    if z in look:return ['three_collinear_shorts',x,y,z]
  for x in shorts:
   for k in sorted(u):
    r=physical(N*x,k)
    if r:return ['physical_companion',*r]
  raise ValueError(('no actual conflict',A,B))
 stages=collections.defaultdict(list);K=collections.Counter();rows_proof=[];all_dead=set()
 for ln in (a.directory/'exhausted.tsv').read_bytes().splitlines():
  wave,m,i,target,n=map(int,ln.split());stages[wave].append((8192*m+i,target,n))
 for wave,ls in sorted(stages.items()):
  this=set()
  for ix,m,n in ls:
   assert ix not in all_dead|this and ix//8192 not in (7,19)
   candidates={ix} if m==-1 else bymark[m]-all_dead
   assert len(candidates)==n and candidates
   proofs=[]
   for j in sorted(candidates):
    reason=conflict(ix,j);K[reason[0]]+=1;proofs.append([j,reason])
   rows_proof.append([wave,ix,m,proofs]);this.add(ix)
  all_dead.update(this)
 for j in all_dead:bits[j//8]^=1<<(j%8)
 marks={int(m):set(r['support']) for m,r in doc(a.geometry/'all-native-meeting-lines.json')['native_marks'].items()};lost={}
 for ix in all_dead:
  for k in rows[ix][1]:
   if not k%N or k in lost or test(mask,k):continue
   s0=k%N;line=arms(k)|{rep[s0]}
   for m,donors in owners[k].items():
    if line&marks[m] and donors<=all_dead:lost[k]=[m,sorted(donors)];break
 for k in lost:
  for d in arms(k):
   q=d*N+k%N;assert not test(mask,q);mask[q//8]|=1<<(q%8)
 b=json.dumps(rows_proof,separators=(',',':')).encode()
 result=dict(condition='Native 7#1352',input_signed=base['bitmask_sha256'],input_native=base['native_sha256'],source_rechecks=dict(K),retired=sorted(all_dead),raw_rows_with_obstructions=len(all_dead),signed_keys_from_lost_carriers=lost,proofs_sha256=sha(b),proofs_zlib_base64=packed(b),updated_cells=sum(v.bit_count() for v in mask),native_remaining=sum(v.bit_count() for v in bits),native19_remaining=base['native19_remaining'],bitmask_sha256=sha(mask),native_sha256=sha(bits),bitmask_zlib_base64=packed(mask),native_zlib_base64=packed(bits))
 a.output.write_text(json.dumps(result,separators=(',',':'))+'\n');print(len(all_dead),len(lost),result['updated_cells'],result['native_remaining'],result['bitmask_sha256'],dict(K))
if __name__=='__main__':main()

"""Export the positive signed closure of each individual native table and optional scalar under 7#1352."""
import argparse,base64,collections,json,hashlib,struct,zlib
from pathlib import Path
N=2187
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(p.read_bytes())
def dec(s):return zlib.decompress(base64.b64decode(s))
def add(a,b):return sum(p*((a//p+b//p)%3) for p in (1,3,9,27,81,243,729))
inv=[add(x,x) for x in range(N)];rep=[min(x,inv[x]) for x in range(N)]
def key(d,s):return N*min(rep[d],rep[add(d,s)],rep[add(d,inv[s])])+s
def main():
 p=argparse.ArgumentParser(description=__doc__)
 for k in ('geometry','rows','baseline','out'):p.add_argument(k,type=Path)
 a=p.parse_args();a.out.mkdir(exist_ok=True,parents=True);h=a.geometry/'host-supply';st=h/'global-short';cur=read(a.baseline);m=dec(cur['bitmask_zlib_base64']);native=dec(cur['native_zlib_base64'])
 assert sha(m)==cur['bitmask_sha256'] and sha(native)==cur['native_sha256']
 raw=a.rows.read_bytes();assert sha(raw)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
 graph=collections.defaultdict(set);hashes={}
 for nm,fp in [('old',h/'exact/single-space-implications.json'),('new',st/'host-supply/single-space-implications.json')]:
  d=read(fp);b=dec(d['implication_pairs_LE32_zlib_base64']);assert sha(b)==d['implication_pairs_LE32_sha256'];hashes[nm]=sha(b)
  for x,y in struct.iter_unpack('<II',b):graph[x].add(y)
 for s,ys in read(st/'translated-intersections.json')['additional_implications_for_unexcluded_shorts'].items():graph[int(s)].update(ys)
 for name,fmt,field in [('wing-short','<IB9H','raw_records_base64'),('wing-long','<IIB4HB','records_base64')]:
  d=read(a.geometry/(name+'.json'));b=base64.b64decode(d[field]);assert sha(b)==d['raw_sha256'];hashes[name]=sha(b)
  for r in struct.iter_unpack(fmt,b):
   if name=='wing-long':graph[r[0]].add(r[1])
   else:graph[r[0]].update(N*z for z in r[6:10])
 def close(start):
  q=list(start);known=set(start)
  while q:
   for y in graph.get(q.pop(),()):
    if y not in known:known.add(y);q.append(y)
  return known
 F=close({key(*map(int,line.split())) for line in (a.geometry/'known.tsv').read_bytes().splitlines()})
 assert len(F)==43 and not any((m[k//8]>>(k%8))&1 for k in F)
 nr=0
 with (a.out/'rows.tsv').open('w') as fh:
  for mark,idx,*ds in struct.iter_unpack('<BH26H',raw):
   i=mark*8192+idx
   if not (native[i//8]>>(i%8))&1:continue
   initial={key(x,t) for x,t in zip(ds[::2],ds[1::2])};extra=sorted(close(initial)-F)
   fh.write(' '.join(map(str,[mark,idx,*ds,len(extra),*extra]))+'\n');nr+=1
 with (a.out/'horn.tsv').open('w') as fh:
  for k in sorted(graph):
   if (m[k//8]>>(k%8))&1:continue
   ex=sorted(close({k})-F-{k})
   if ex:fh.write(' '.join(map(str,[k,len(ex),*ex]))+'\n')
 assert nr==cur['native_remaining']
 (a.out/'fixed.tsv').write_text('\n'.join(map(str,sorted(F)))+'\n');(a.out/'mask.bin').write_bytes(m)
 info=dict(condition='Native 7#1352',signed_sha256=sha(m),native_sha256=sha(native),rows=nr,inputs=hashes,export_sha256={n:sha((a.out/n).read_bytes()) for n in ['rows.tsv','horn.tsv','fixed.tsv']})
 (a.out/'manifest.json').write_text(json.dumps(info,separators=(',',':'))+'\n');print(nr,info['export_sha256'])
if __name__=='__main__':main()

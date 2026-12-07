"""Write one independently replayable sign word per physical panel multiset."""
import gzip,hashlib,json,sys
from pathlib import Path
base=Path(__file__).resolve().parent
start,end=map(int,sys.argv[1:3]);p=base/'orientation-results'
def read(j):
 d=j.read_bytes()
 return json.loads(gzip.decompress(d) if j.suffix=='.gz' else d)
def compressed(name, obj):
 data=(json.dumps(obj,separators=(',',':'))+'\n').encode()
 compressed=gzip.compress(data,compresslevel=6,mtime=0);target=p/name
 target.write_bytes(compressed)
 return {'bytes':len(data),'gzipBytes':len(compressed),'sha256':hashlib.sha256(data).hexdigest(),'gitBlob':hashlib.sha1(b'blob '+str(len(compressed)).encode()+b'\0'+compressed).hexdigest()}
seen=set();certs={518:[],530:[],562:[],574:[]};unique={s:0 for s in certs}
for i in range(start,end,50):
 fname='scanned-%04d-50.json'%i
 file=p/(fname+'.gz')
 if not file.exists():file=p/fname
 d=read(file)
 for s,rows in d['panels'].items():
  side=int(s)
  for rep,tiles in rows:
   labels=tuple(sorted(t[0] for t in tiles))
   if (side,labels) in seen:continue
   seen.add((side,labels))
   signs=sum(1<<j for j,(_,x,y,w,h) in enumerate(tiles) if w>h)
   certs[side].append([rep,format(signs,'x')])
   unique[side]+=len(labels)==len(set(labels))
detail={};summary=read(p/f'frame-summary-{start:04d}-{end:04d}.json')
for side,rows in certs.items():
 assert len(rows)==summary['sides'][str(side)]['multisets']
 assert unique[side]==summary['sides'][str(side)]['distinctLabelSets']
 for j in range(0,len(rows),10000):
  name=f'physical-{side}-{start:04d}-{end:04d}-{j:05d}.json.gz';detail[name]=compressed(name,rows[j:j+10000])
source=read(base/'topology-representatives.json')
for j in range(0,len(source),400):
 name=f'contact-topologies-{j:04d}.json.gz'
 if not (p/name).exists():detail[name]=compressed(name,source[j:j+400])
 else:
  d=(p/name).read_bytes();detail[name]={'bytes':len(gzip.decompress(d)),'gzipBytes':len(d),'sha256':hashlib.sha256(gzip.decompress(d)).hexdigest(),'gitBlob':hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest()}
summary['archives']=detail;summary['semantics']={'topologies':'[original record path, immutable Git blob, original row, board side, list of [k,x,y,w,h]], indices are zero-based','physical':'key includes target side; [contact representative, hexadecimal bits], bit j is 1 iff the jth rectangle is wider than high','allocation':'Duplicate effective labels require distinct compatible raw replacements. A side-518 square with all distinct labels is directly a raw-oblong square; completion of a prefix remains separate.'}
(p/f'frame-certificates-{start:04d}-{end:04d}.json').write_text(json.dumps(summary,separators=(',',':'))+'\n')
print({s:[len(certs[s]),unique[s]] for s in certs},sum(d['gzipBytes'] for d in detail.values()),flush=True)

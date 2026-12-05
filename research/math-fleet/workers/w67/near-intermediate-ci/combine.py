"""Merge complete source partitions, remap every witness, and hash the merged streams."""
import argparse,gzip,hashlib,itertools,json,math,struct
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--stage',required=True);p.add_argument('--in',type=Path,dest='incoming',required=True);p.add_argument('--out',required=True,type=Path);p.add_argument('--shards',required=True,type=int);a=p.parse_args()
n,e=map(int,a.stage.split('-'));mw=(math.comb(n,3)+7)//8;lw=(math.comb(n-1,2)+7)//8;ww=4+lw+4+(n+1)//2
folders={};total=None
for f in a.incoming.rglob('receipt.json'):
 r=json.loads(f.read_bytes())
 if r.get('stage')!=a.stage:continue
 j=r['shard'];assert j not in folders and r['shards']==a.shards and j in range(a.shards)
 if total is None:total=r['parents_total']
 assert r['parents_total']==total and r['source_first']==j*total//a.shards and r['source_stop']==(j+1)*total//a.shards
 folders[j]=(f.parent,r)
assert len(folders)==a.shards
reverse=bytes(int(f'{i:08b}'[::-1],2) for i in range(256))
masks=set()
def part(dir,info,ext):
 z=(dir/(ext+'.gz')).read_bytes();l,rawh,zh=info['files'][ext]
 assert hashlib.sha256(z).hexdigest()==zh
 raw=gzip.decompress(z);assert len(raw)==l and hashlib.sha256(raw).hexdigest()==rawh
 return raw
for folder,r in folders.values():
 b=part(folder,r,'masks');assert len(b)==r['all_checked_fourset_free_children']*mw
 masks.update(b[j:j+mw] for j in range(0,len(b),mw))
roster=sorted(masks,key=lambda q:q.translate(reverse));order={m:i for i,m in enumerate(roster)};del masks
a.out.mkdir(parents=True,exist_ok=True);maskhash=hashlib.sha256();mfile=a.out/'masks.gz'
with mfile.open('wb') as out,gzip.GzipFile(fileobj=out,mode='wb',compresslevel=6,mtime=0) as gz:
 for m in roster:gz.write(m);maskhash.update(m)
whash=hashlib.sha256();count=0;wfile=a.out/'witness.gz'
with wfile.open('wb') as out,gzip.GzipFile(fileobj=out,mode='wb',compresslevel=6,mtime=0) as gz:
 for j in range(a.shards):
  folder,r=folders[j];b=part(folder,r,'masks');idx=[order[b[k:k+mw]] for k in range(0,len(b),mw)]
  raw=bytearray(part(folder,r,'witness'));rows=r['exact_labelled_reconstructions'];assert len(raw)==rows*ww
  for k in range(0,len(raw),ww):
   src=struct.unpack_from('<I',raw,k)[0];child=struct.unpack_from('<I',raw,k+4+lw)[0]
   assert src<r['source_rows'] and child<len(idx)
   struct.pack_into('<I',raw,k,src+r['source_first']);struct.pack_into('<I',raw,k+4+lw,idx[child])
  count+=rows;whash.update(raw);gz.write(raw)
out={'stage':a.stage,'complete_shards':a.shards,'complete_source_rows':total,'nonisomorphic_children':len(roster),'labelled_maps_after_degree_profile_symmetry':count,'mask_sha256':maskhash.hexdigest(),'witness_sha256':whash.hexdigest(),'mask_gzip_sha256':hashlib.file_digest(mfile.open('rb'),'sha256').hexdigest(),'witness_gzip_sha256':hashlib.file_digest(wfile.open('rb'),'sha256').hexdigest(),'scope':'Native finite classification using complete predecessor rosters.'}
(a.out/'receipt.json').write_text(json.dumps(out,sort_keys=True)+'\n');print(json.dumps(out))

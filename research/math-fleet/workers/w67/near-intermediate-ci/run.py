"""Reconstruct exact source slices, enumerate and replay each canonical near-extremal stage."""
import argparse, gzip, hashlib, io, itertools, json, math, os, shutil, subprocess, tarfile
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--stage',choices=['7-23','12-133','14-219'],required=True);p.add_argument('--shard',type=int,required=True);p.add_argument('--shards',type=int,required=True);p.add_argument('--config',type=Path,required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--input-check',action='store_true');a=p.parse_args()
config=json.loads(a.config.read_bytes());cfg=config['stages'][a.stage]
assert 0<=a.shard<a.shards<=512
db=Path('object-store').resolve();subprocess.run(['git','init','-q','--bare',str(db)],check=True)
objects=list(config['source'].values())+list(cfg['inputs'].values());assert all(len(s)==40 and all(c in '0123456789abcdef' for c in s) for s in objects)
subprocess.run(['git','-C',str(db),'fetch','-q','--depth=1','--no-tags','https://github.com/tharunekam/math-work.git',*dict.fromkeys(objects)],check=True)
def read(oid):
 raw=subprocess.check_output(['git','-C',str(db),'cat-file','blob',oid]);assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==oid;return raw
for name,oid in config['source'].items():Path(name).write_bytes(read(oid))
def unpackbits(data,n,e):
 w=(math.comb(n,3)+7)//8;assert len(data)%w==0
 for j in range(0,len(data),w):
  mask=int.from_bytes(data[j:j+w],'little');assert mask.bit_count()==e and mask.bit_length()<=math.comb(n,3)
  yield format(mask,f'0{math.comb(n,3)}b')[::-1]
inp=cfg['inputs']
if a.stage=='7-23':
 higher=json.loads(gzip.decompress(read(inp['higher'])));s=higher['s6e14'];assert len(s)==1 and s[0].count('1')==14
 # Two copies of one known source test cross-shard deduplication and both source offsets.
 rows=iter([s[0],s[0]])
elif a.stage=='12-133':
 z=b''.join(read(inp[f'near-{i}']) for i in range(3));assert hashlib.sha256(z).hexdigest()=='be3e49af606588d24856ed90975c343d65ac57a4eb0ec3aac9ae7e648ef2f97b'
 raw=gzip.decompress(z);higher=json.loads(gzip.decompress(read(inp['higher'])));rows=itertools.chain(unpackbits(raw,11,100),higher['s11e101'],higher['s11e102'])
else:
 with tarfile.open(fileobj=io.BytesIO(read(inp['near']))) as tf:raw=gzip.decompress(tf.extractfile('verified13.masks.gz').read())
 assert hashlib.sha256(raw).hexdigest()=='1f02276acd28521b396c01ef25d4b48f2d1b4ca859b5078ae961e2faf4c2e2c7'
 higher=read(inp['higher']).decode().splitlines();assert len(higher)==138
 rows=itertools.chain(unpackbits(raw,13,173),higher)
n=int(a.stage.split('-')[0])-1;target=int(a.stage.split('-')[1]);count=0;take=0
lo=a.shard*cfg['parents']//a.shards;hi=(a.shard+1)*cfg['parents']//a.shards
with Path('selected.txt').open('w') as data:
 for i,row in enumerate(rows):
  count+=1
  if lo<=i<hi:data.write(row+'\n');take+=1
assert count==cfg['parents'] and take==hi-lo and take>0
if a.input_check:
 a.out.mkdir(parents=True,exist_ok=True)
 report={'stage':a.stage,'complete_source_rows':count,'tested_source_range':[lo,hi],'selected_text_sha256':hashlib.sha256(Path('selected.txt').read_bytes()).hexdigest()}
 (a.out/'input.json').write_text(json.dumps(report,sort_keys=True)+ '\n');print(json.dumps(report));raise SystemExit(0)
for cmd in [['cc','-O3','-std=c11','-c','enumerate.c','-o','enumerate.o'],['c++','-O3','-std=c++17','-c','canon.cpp','-o','canon.o'],['c++','-O3','-std=c++17','sink.cpp','canon.o','enumerate.o','-o','solve'],['c++','-O3','-std=c++17','verify.cpp','-o','verify']]:subprocess.run(cmd,check=True)
a.out.mkdir(parents=True,exist_ok=True)
result=subprocess.run(['./solve',str(n),str(target),'15000000000','selected.txt','children.txt','trace.txt'],capture_output=True,text=True)
(a.out/'solver.txt').write_text(result.stdout+result.stderr);result.check_returncode();assert 'complete=1' in result.stdout
test=subprocess.run(['./verify',str(n),str(target),'selected.txt','children.txt','trace.txt','verified'],capture_output=True,text=True,check=True);r=json.loads(test.stdout)
assert r['source_rows']==take and r['old_order']==n and r['size']==target
r|={'stage':a.stage,'shard':a.shard,'shards':a.shards,'source_first':lo,'source_stop':hi,'parents_total':count,'retained_maps':'least lexicographic sorted degree profile among maximal deletions; all ties retained','files':{}}
for ext in ['masks','witness']:
 d=Path('verified.'+ext).read_bytes();z=gzip.compress(d,compresslevel=6,mtime=0);(a.out/(ext+'.gz')).write_bytes(z);r['files'][ext]=[len(d),hashlib.sha256(d).hexdigest(),hashlib.sha256(z).hexdigest()]
(a.out/'receipt.json').write_text(json.dumps(r,sort_keys=True)+'\n');print(json.dumps(r))

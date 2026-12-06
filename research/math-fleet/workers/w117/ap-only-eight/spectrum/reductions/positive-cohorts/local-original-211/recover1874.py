import gzip,hashlib,json,os,subprocess,zipfile
from pathlib import Path
from broad_driver import positive,rows,verify
base=Path.cwd()
dest=Path('/home/agent/w117-local1874')
manifest=json.loads((base/'case1874-complete.json').read_text())
assert manifest['guard']==json.loads((base/'roster.json').read_text())[1874]
for name in ['outer','middle','inner']:
 n=manifest[name]
 positive(rows+[[-v for v in s] for s in n['children']],n['parent'],n['hints'])
for ent in manifest['local']:
 key=ent['key'];seed=ent['guard'];out=dest/(key+'.u16.gz')
 if not out.exists():
  order=dest/(key+'.order');raw=dest/(key+'.u16')
  subprocess.run(['node',base/'edge_order.cjs',json.dumps(seed),order],check=True)
  p=subprocess.run([base/'ranked-c',base/'original.cnf',raw,str(ent['nodes']+1),*map(str,seed)],env={**os.environ,'W117_EDGE_ORDER':str(order)},stdout=subprocess.PIPE)
  if p.returncode!=20:raise ValueError((key,p.returncode,p.stdout))
  b=raw.read_bytes()
  assert hashlib.sha256(b).hexdigest()==ent['raw_sha256'],key
  out.write_bytes(gzip.compress(b,compresslevel=4,mtime=0));raw.unlink()
 b=gzip.decompress(out.read_bytes())
 assert hashlib.sha256(b).hexdigest()==ent['raw_sha256']
 assert verify(b,seed)=={f:ent[f] for f in ['nodes','forced','branch','conflicts','maxdepth']}
 print(key,ent['nodes'],flush=True)
from collect import packed
bundle={e['key']+'.u16.gz':(dest/(e['key']+'.u16.gz')).read_bytes() for e in manifest['local']}
bundle['complete.json']=(base/'case1874-complete.json').read_bytes()
arc=Path('/home/agent/w117-ranked-archive/1874.zip');packed(arc,bundle)
h=hashlib.sha256(arc.read_bytes()).hexdigest()
rec=dict(id=1874,guard=manifest['guard'],native_complete=True,ordinary_lean=False,whole_H4_proved=False,sha256=h,bytes=arc.stat().st_size,original_words=manifest['total_words'],local_words=manifest['local_words'],local_tapes=len(manifest['local']),hosted_tapes=len(manifest['outer']['hosted']),hosted_source_run=47659646066)
Path('/home/agent/w117-ranked-archive/1874.receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
print('ALL 1874',h,flush=True)

"""Resume the W870 recent native tree audit. Every completed slice survives loss of the runner."""
from pathlib import Path
import json,gzip,sqlite3,zlib,subprocess as sp
D=Path(__file__).resolve().parent;A=D.parents[1]/'selection-a087597';R=D.parents[1]/'dec6-registry';O=D/'resume';O.mkdir(exist_ok=True);gread=lambda p:json.load(gzip.open(p))
bind=gread(D/'directory-custody.json.gz');tar=json.load(open(R/'w870-publication-clearance.json'));guards=set(tar['routes_and_ancestor_proofs']);key=tar['problem_id'];which=lambda n:any(p.endswith('/'+n) for p in guards) or n.startswith(key+'.');
needed={h for k in ['pr','2318','2330'] for info in bind['scopes'][k].values() for h in info.values()};data={}
db=sqlite3.connect('file:'+str(A/'names.sqlite')+'?mode=ro',uri=True);focus={i:n for i,n in db.execute('select id,name from names') if which(n)}
for oid,n,p in db.execute('select sha,n,mask from dirs'):
 if oid in needed:
  bits=zlib.decompress(p);assert sum(x.bit_count() for x in bits)==n;data[oid]=[s for i,s in focus.items() if i//8<len(bits) and bits[i//8]&(1<<(i%8))]
db.close()
def partial(p):return zlib.decompressobj(31).decompress(p.read_bytes())
def consume(namesbin, rows, truncated=False):
 ns=[n.decode() for n in namesbin.split(b'\0')[:-1]]; f={i:n for i,n in enumerate(ns) if which(n)}
 for row in rows.split(b'\n')[:-1]:
  oid,count,hx=row.split(b'\t');oid=oid.decode();bb=bytes.fromhex(hx.decode());
  if oid not in needed:continue
  if truncated and int.from_bytes(bb,'little').bit_length()>len(ns):continue
  assert sum(x.bit_count() for x in bb)==int(count);hits={n for i,n in f.items() if i//8<len(bb) and bb[i//8]&(1<<(i%8))}
  if oid in data:assert set(data[oid])==hits
  data[oid]=sorted(hits)
consume(partial(D/'names.bin.gz'),partial(D/'dirs.tsv.gz'),True)
for d in sorted(O.glob('batch*')):
 if (d/'complete').exists():consume(gzip.decompress((d/'names.gz').read_bytes()),gzip.decompress((d/'rows.gz').read_bytes()))
missing=sorted(needed-set(data));print('Initial recent trees',len(needed),'fully captured',len(data),'remaining',len(missing),flush=True)
for i in range(0,len(missing),100):
 group=missing[i:i+100];d=O/('batch-'+group[0]);d.mkdir(exist_ok=True); q=sp.Popen(['git','--no-lazy-fetch','-C',str(A/'pr.git'),'-c','core.deltaBaseCacheLimit=32m','cat-file','--batch'],stdin=sp.PIPE,stdout=sp.PIPE);q.stdin.write(('\n'.join(group)+'\n').encode());q.stdin.close();sp.run([str(D/'index-trees'),str(d/'names.gz'),str(d/'rows.gz')],stdin=q.stdout,stdout=sp.DEVNULL,check=True);q.stdout.close();assert q.wait()==0;consume(gzip.decompress((d/'names.gz').read_bytes()),gzip.decompress((d/'rows.gz').read_bytes()));(d/'complete').write_text('ok\n');print(len(data),'/',len(needed),flush=True)
assert set(data)==needed
report={}
for k in ['pr','2318','2330']:
 roots=bind['scopes'][k]; rows=bind['heads'][k]; report[k]={'matched':{},'unavailable':{}}
 for tag,c in rows.items():
  if c not in roots:report[k]['unavailable'][tag]=c;continue
  p=[folder+'/'+n for folder,h in roots[c].items()for n in data[h] if folder+'/'+n in guards or n.startswith(key+'.')]
  if p:report[k]['matched'][tag]=p
 report[k]['versions']=len(rows);report[k]['native_originals']=len(rows)-len(report[k]['unavailable'])
report['four_recovered_original_trees']={};r=json.load(open(A/'hole-reconciliation.json'))
for k,v in r.items():
 if 'folders' not in v:continue
 hits=[]
 for folder,h in v['folders'].items():
  b=sp.check_output(['git','--no-lazy-fetch','-C',str(R/'67599-five.git'),'ls-tree','--name-only','-z',h]);hits += [folder+'/'+n.decode()for n in b.split(b'\0') if n and (folder+'/'+n.decode() in guards or n.decode().startswith(key+'.'))]
 report['four_recovered_original_trees'][k]=hits
old=json.load(open(A/'prior-verified-patches.json'));missing=report['pr']['unavailable'];assert len(missing)==5 and len(report['four_recovered_original_trees'])==4
sole=(set(missing)-set(report['four_recovered_original_trees'])).pop();z=old[sole];assert z['head']==sole.split('@')[1] if 'head'in z else z.get('tip',z.get('patch_tip'))==sole.split('@')[1];report['fifth_original_patch']={sole:z['files']};assert len(z['files'])>0;report['cutoff']='2026-12-06T23:30:30Z';report['exact_target']=key;report['original_unique_recent_trees']=len(needed);report['watch']=sorted(guards);(D/'complete-W870-delta.json').write_text(json.dumps(report,indent=2)+'\n');print('W870 full',[(k,len(report[k]['matched']))for k in ['pr','2318','2330']],report['four_recovered_original_trees'],report['fifth_original_patch'],flush=True)

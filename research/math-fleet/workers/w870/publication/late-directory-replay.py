"""Authenticate each distinct complete source directory for the two bounded W870 supplements."""
from pathlib import Path
import gzip,hashlib,json,subprocess as sp
D=Path(__file__).resolve().parent; R=D.parents[1]/'dec6-registry'; O=D/'dec7-0009'; O.mkdir(exist_ok=True)
g=json.load(open(D/'complete-W870-delta.json')); guards=set(g['watch']); target=g['exact_target']
src={k:json.load(open(R/f'clearance-{k}-native.json')) for k in ['2348','0009']}
trees=sorted({v for x in src.values() for dirs in x['source_directories'].values() for v in dirs.values()})
hits={};tot=0
for i in range(0,len(trees),60):
 h=trees[i:i+60]; group=O/h[0]; group.mkdir(exist_ok=True)
 if not (group/'complete').exists():
  with (group/'input').open('w') as f: f.write('\n'.join(h)+'\n')
  with (group/'input').open() as f:
   p=sp.Popen(['git','--no-lazy-fetch','-C',str(R/'delta2225.git'),'-c','core.deltaBaseCacheLimit=24m','cat-file','--batch'],stdin=f,stdout=sp.PIPE)
   sp.run([str(D/'index-trees'),str(group/'names.gz'),str(group/'rows.gz')],stdin=p.stdout,stdout=sp.DEVNULL,check=True)
   p.stdout.close();assert p.wait()==0
  (group/'complete').write_text('ok\n')
 names=gzip.decompress((group/'names.gz').read_bytes()).decode().split('\0')[:-1]
 focuses={j:n for j,n in enumerate(names)if n.startswith(target+'.') or any(p.endswith('/'+n)for p in guards)}
 for row in gzip.decompress((group/'rows.gz').read_bytes()).splitlines():
  oid,count,encoded=row.split(b'\t');b=bytes.fromhex(encoded.decode());assert sum(x.bit_count()for x in b)==int(count);tot+=int(count);hits[oid.decode()]=[n for j,n in focuses.items()if j//8<len(b) and b[j//8]&(1<<(j%8))]
 print(len(hits),'/',len(trees),flush=True)
assert set(hits)==set(trees)
res={'exact_target':target,'guards':sorted(guards),'unrestricted_descendants':True,'authenticated_directory_count':len(trees),'authenticated_entries':tot,'windows':{}}
for k,x in src.items():
  assert not x['unresolved_heads'] and not x['errors'] and set(x['head_commit'])==set(x['source_directories'])
  y={head:[f'{d}/{n}' for d,oid in fs.items() for n in hits[oid] if n.startswith(target+'.') or f'{d}/{n}' in guards]for head,fs in x['source_directories'].items()}
  roster=R/f'clearance-{k}-roster.json'; source=R/f'clearance-{k}-native.json'
  res['windows'][k]={'query':json.load(open(roster))['query'],'versions':len(y),'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'roster_sha256':hashlib.sha256(roster.read_bytes()).hexdigest(),'matching_heads':{a:b for a,b in y.items()if b}}
(D/'complete-W870-0009.json').write_text(json.dumps(res,indent=2)+'\n');print(res['windows'],flush=True)

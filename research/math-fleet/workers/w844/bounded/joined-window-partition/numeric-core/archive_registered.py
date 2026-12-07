"""Preserve a transitive, independently replayable original Lean segment certificate."""
from pathlib import Path
import hashlib,json,re,sys,subprocess,datetime
p=Path(__file__).resolve().parent
name=sys.argv[1]
order=[];seen=set();records={}
def take(n):
 if n in seen:return
 path=p/(n+'.lean');s=path.read_bytes()
 if not path.is_file():raise ValueError(n)
 deps=re.findall(r'^(?:public )?import ([^\s]+)',s.decode(),re.M)
 for d in deps:
  if d.startswith('Init'):continue
  take(d)
 r=json.loads((p/(n+'.receipt.json')).read_text())
 assert r['exit']==0 and r['source_sha256']==hashlib.sha256(s).hexdigest()
 assert 'error:' not in r['stdout'] and 'sorryAx' not in r['stdout'] and r['stderr']==''
 records[n]={'dependencies':deps,'source_git':hashlib.sha1(b'blob '+str(len(s)).encode()+b'\0'+s).hexdigest(),'source_sha256':r['source_sha256'],'source_bytes':len(s),'original_checker':r}
 seen.add(n);order.append(n)
take(name)
stem='kernel-'+name
report={'module':name,'verified_through':records[name]['original_checker']['end'],'native_modules_in_topological_order':order,'modules':records,'max_single_process_rss_kib':max(t['original_checker']['maximum_rss_kib'] for t in records.values()),'source_files':'numeric-core/{module}.lean','lean':'4.33.1','registered_scope':'Exact evaluations in the original two-segment interval; standalone imports only ordinary Lean core. Original canonical file/registered prerequisite must additionally pass stock checker.','provenance_file':'measured-input.json','original_346_primes':True}
(p/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
repo='research/math-fleet/workers/w844/bounded/joined-window-partition/numeric-core/'
relative='w844-join-validation/late-helper-fixes/'
files=[n+'.lean' for n in order]+[stem+'.json','archive_registered.py','close_registered_rows.py','sparse_boundaries.py','split_sparse_modules.py','compose_micro.py','sparse-boundaries.json','sparse-original-lint.json','sparse-option-spacing-diagnostic.json','render_cached_levels.py','render_cached_blocks.py','cached-level-identities.json']
for n in ('CachedLevels','CachedBlocks','CachedPilot'):
 files.extend([n+'.lean',n+'.receipt.json'])
(p/(stem+'-files.json')).write_text(json.dumps([[repo+n,relative+n] for n in files],indent=2)+'\n')
print(len(order),'modules and',sum(r['source_bytes'] for r in records.values()),'source bytes;',report['max_single_process_rss_kib'],'KiB maximal Lean RSS;',len(files),'entries')

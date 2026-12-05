from pathlib import Path
import hashlib,json,io,tarfile,sys
here=Path(__file__).resolve().parent;wd=Path(sys.argv[1])
m=json.loads((here/'combined-manifest.json').read_bytes());new=json.loads((here/'manifest.json').read_bytes());ix={r['i'] for r in new}
rs=[json.loads(((here if r['i'] in ix else here.parent/'small-boards')/'receipts'/(r['module']+'.json')).read_bytes()) for r in m]
root=json.loads((here/'root852.json').read_bytes());count=json.loads((here/'residual-count.json').read_bytes())
assert all(r['exit']==0 and not r['stderr'] and 'warning:' not in r['stdout'] and 'sorryAx' not in r['stdout'] for r in rs+[root,count])
arc=here/'lean-sources.tar.xz'
with tarfile.open(arc,'w:xz',preset=9) as tar:
 for n in [r['module'] for r in m]+['Root852','Count852']:
  p=wd/(n+'.lean');data=p.read_bytes();t=tarfile.TarInfo(p.name);t.mode=0o644;t.size=len(data);t.mtime=0;tar.addfile(t,io.BytesIO(data))
r=dict(additional=len(new),branching_cases=len(m),geometric_rows=sum(x['rows'] for x in m),terminal_worlds=sum(x['terminals'] for x in m),direct_cases=911,verified_actual_cases=911+len(m),remaining=852,outer_pairs=22500,archive_sha256=hashlib.sha256(arc.read_bytes()).hexdigest(),archive_bytes=arc.stat().st_size,case_seconds=round(sum(x['seconds'] for x in rs),3),max_case_rss_kib=max(x['peak_rss_kib'] for x in rs),root_sha256=root['olean_sha256'],count_sha256=count['olean_sha256'])
(here/'summary.json').write_text(json.dumps(r,indent=2)+'\n');print(r)

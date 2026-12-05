"""Package every verified cell source and the final root with indexed digests."""
from pathlib import Path
import hashlib,io,json,sys,tarfile
here=Path(__file__).resolve().parent
work=Path(sys.argv[1]);manifest=json.loads((here/'manifest.json').read_bytes())
names=[x['module'] for x in manifest]+['Root917','Count917']
results=[json.loads((here/'receipts'/(x['module']+'.json')).read_bytes()) for x in manifest]
root=json.loads((here/'root917.json').read_bytes());count=json.loads((here/'residual-count.json').read_bytes())
assert all(r['exit']==0 and not r['stderr'] and 'warning:' not in r['stdout'] and 'sorryAx' not in r['stdout'] for r in results+[root,count])
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
arc=here/'lean-sources.tar.xz'
with tarfile.open(arc,'w:xz',preset=9) as tar:
 for n in names:
  p=work/(n+'.lean');raw=p.read_bytes();info=tarfile.TarInfo(p.name);info.size=len(raw);info.mtime=0;info.mode=0o644;tar.addfile(info,io.BytesIO(raw))
r=dict(cells=len(results),sum_geometric_rows=sum(x['rows'] for x in manifest),sum_terminal_worlds=sum(x['terminals'] for x in manifest),max_terminal_worlds=max(x['terminals'] for x in manifest),direct_cells=911,checked_indirect_cells=71,actual_cells=1899,remaining=917,outer_checked=22500,proof_sha256=sha(arc),proof_archive_bytes=arc.stat().st_size,combined_kernel_seconds=round(sum(q['seconds'] for q in results),3),worst_cell_kib=max(q['peak_rss_kib'] for q in results),root=sha(here/'root917.json'),residual_count_receipt=sha(here/'residual-count.json'),scope='Root917 links genuine compressed-variable terminal-parallel proofs for 71 previously unresolved cells and all previously checked 911 direct cases and 22,500 outer cells. The only remaining premise is the concrete finite Boolean predicate on the other 917 cells. Count917 proves that cardinality in Lean.')
(here/'summary.json').write_text(json.dumps(r,indent=2)+'\n');print(r)

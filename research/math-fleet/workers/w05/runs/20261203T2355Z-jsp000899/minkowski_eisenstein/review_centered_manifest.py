"""Independent coverage/hash reconciliation for the recorded 49-site run.
This does not rerun the exhaustive search or certify the original conjecture.
"""
from pathlib import Path
import gzip,hashlib,json,collections

root=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
raw=gzip.decompress((root/'centered_grid_input.txt.gz').read_bytes())
lines=raw.splitlines(keepends=True)
nf,nt=map(int,lines[0].split())
assert (nf,nt)==(60,480)
start=3+nf+nt
header=b''.join(lines[:start]);rows=lines[start:]
summary=json.loads((root/'centered_grid_summary.json').read_text())
assert sha(raw)==summary['entire_input_sha256']
records=[json.loads(s) for s in (root/'centered_grid_shard_manifest.jsonl').read_text().splitlines()]
position=0;counts=collections.Counter();strata=collections.Counter();maximum=0
for rec in records:
    assert rec['exit']==0 and rec['first_row']==position
    block=rows[position:position+rec['rows']]
    assert len(block)==rec['rows'] and sha(header+b''.join(block))==rec['input_sha256']
    assert rec['binary_sha256']==summary['binary_sha256']
    assert rec['candidate_rows']==[] and rec['counts']['candidates']==0
    assert rec['counts']['strata']==len(block)
    position+=len(block);counts.update(rec['counts'])
assert position==len(rows)==244015 and dict(counts)==summary['counts']
assert len(records)==summary['shards']==120
for row in rows:
    v=list(map(int,row.split()));rank=v[0]
    assert rank in (1,2,3,4) and len(v)==1+4*rank
    strata[rank]+=1;maximum=max(maximum,max(map(abs,v[1:])))
assert dict(strata)=={4:1,3:1052,2:213159,1:29803}
assert maximum==6348
report={'source_sha256':sha(Path(__file__).read_bytes()),'verified_input_sha256':sha(raw),
    'independent_manifest_reconciliation':'pass','full_search_independently_replayed':False,
    'strata_by_basis_size':dict(strata),'maximum_basis_coordinate':maximum,
    'shards':len(records),'counts':dict(counts)}
(root/'centered_manifest_review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))

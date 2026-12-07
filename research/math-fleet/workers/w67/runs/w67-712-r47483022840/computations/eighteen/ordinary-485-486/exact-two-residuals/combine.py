"""Check all model/pair accounting after both baseline ranges finish."""
from collect import collect
from hashlib import sha1
from itertools import combinations
from pathlib import Path
import json,sys
def blob(p):
    x=p.read_bytes();return sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest()
rpath=Path(sys.argv[1]);p=Path(sys.argv[2]);rs=json.loads(rpath.read_text())
inputs=list(map(Path,sys.argv[3:]))
data=collect(inputs)
assert set(data)==set(range(823)) and rs['exit_status']==0 and rs['pair_list_git_blob']==blob(p)
spec={tuple(map(int,s.split()))for s in p.read_text().splitlines()}
outcomes=rs['stdout'].splitlines()
assert len(outcomes)==len(spec) and all(s.startswith('closed ') for s in outcomes)
assert {tuple(map(int,s.split()[1:4]))for s in outcomes}==spec
missing={(n,i,j)for n,req in data.items()for i,j in req}
assert missing<=spec,sorted(missing-spec)
print(json.dumps({'ordinary_models':823,'marked_pairs_per_model':153,'total_marked_pairs':823*153,
    'baseline_certified_pairs':823*153-len(missing),'baseline_residual_pairs':len(missing),
    'supplement_certified_pairs':len(spec),'unresolved_pairs':0,'baseline_logs':{p.name:blob(p)for p in inputs},
    'supplement_receipt_git_blob':blob(rpath)},indent=2))

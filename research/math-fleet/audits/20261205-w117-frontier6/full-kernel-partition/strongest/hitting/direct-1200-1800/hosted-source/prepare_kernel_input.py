"""Extract one authenticated source-checked search artifact for the ordinary Lean canonical binder."""
from pathlib import Path
import gzip
import hashlib
import json
import subprocess
import sys
import zipfile

root, index, dest = Path(sys.argv[1]).resolve(), int(sys.argv[2]), Path(sys.argv[3]).resolve()
dest.mkdir(parents=True, exist_ok=True)
source = root / 'full-kernel-partition/strongest/hitting'
receipt_path = Path(__file__).with_name('first-4-and-exact-1438.json')
packet = json.loads(receipt_path.read_bytes())
assert index in packet['new_ids']
job, entry = next((job, sub) for job in packet['jobs'] for sub in job['positive'] if sub['id'] == index)
archive = dest / 'source-artifact.zip'
url = 'repos/tharunekam/math-work/actions/artifacts/{}/zip'.format(job['artifact_id'])
with archive.open('wb') as output:
    subprocess.run(['gh', 'api', url], stdout=output, check=True)

def sha(data):
    return hashlib.sha256(data).hexdigest()

assert sha(archive.read_bytes()) == job['artifact_sha256'].removeprefix('sha256:')
assert archive.stat().st_size == job['artifact_bytes']
with zipfile.ZipFile(archive) as bundle:
    scope = json.loads(bundle.read('scope.json'))
    original = json.loads(bundle.read(f'{index}.json'))
    packed = bundle.read(f'{index}.u16.gz')
assert scope['checkout'] == packet['source_commit'] and index in scope['positive']
assert original['source_checked'] is True and original['exit'] == 20
assert original['canonical_id'] == index and original['guard'] == entry['guard']
assert original['formula_sha256'] == packet['original_sha256']
assert original['source_roster_git'] == packet['canonical_roster_blob']
assert original['original_proof'] == entry['replay']
assert sha(packed) == original['compressed_sha256']
raw = gzip.decompress(packed)
assert sha(raw) == original['original_ordinal_sha256']
raw_name = f'case{index}.u16'
(dest / raw_name).write_bytes(raw)
roster = source / 'regional-first-four/canonical-roster.json'
formula = Path('evidence/research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/inputs/formula.cnf').resolve()
output = subprocess.check_output(['node', str(source / 'regional-first-four/check.cjs'), str(formula), str(roster), str(index), str(dest / raw_name)], text=True)
replay = json.loads(output)
for key, original_key in [('nodes','nodes'),('conflicts','true_conflicts'),('branch','multiway_resolutions'),('forced','single_red_inferences')]:
    assert replay[key] == entry['replay'][original_key]
header = b'blob ' + str(len(raw)).encode() + b'\0'
meta = dict(id=index, file=raw_name, sha256=sha(raw), git=hashlib.sha1(header+raw).hexdigest(), bytes=len(raw), nodes=replay['nodes'], replay=replay)
(dest / 'direct.json').write_text(json.dumps([meta], indent=2)+'\n')
output_dir = Path('receipts')
output_dir.mkdir(exist_ok=True)
(output_dir / 'input-source.json').write_text(json.dumps(dict(source_job=job['job_id'],artifact=job['artifact_id'],archive_sha256=sha(archive.read_bytes()),canonical=meta,original=original),indent=2)+'\n')
print('Source-authenticated input', index, sha(raw), replay, flush=True)

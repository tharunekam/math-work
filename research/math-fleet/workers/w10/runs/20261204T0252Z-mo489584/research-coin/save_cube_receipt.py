"""Preserve the successful finite-cube source, receipt, and current research."""
from pathlib import Path
import datetime
import hashlib
import json
import shutil

ROOT = Path('/workspace/scratch/71932e91bba4')
OUT = ROOT / 'coin-checkpoint'
PREFIX = Path('research/math-fleet/workers/w10/runs/20261204T0252Z-mo489584')
PACKET = OUT / PREFIX
NOW = datetime.datetime.now(datetime.timezone.utc).isoformat()
EVIDENCE = '8b7b087283996f37a2685915c643faa034bb9b55'
RUN = 'https://github.com/tharunekam/math-work/actions/runs/47267460024'
receipt_dir = ROOT / 'research-coin/finite-cube/receipt'
receipt = json.loads((receipt_dir / 'cube-check.json').read_text())
assert receipt['checked'] and receipt['axioms_allowed'] and receipt['kernel_exit_code'] == 0
assert receipt['official_checked'] is False and receipt['root_solved'] is False
assert hashlib.sha256((receipt_dir / 'FiniteCube.lean').read_bytes()).hexdigest() == receipt['source_sha256']
assert hashlib.sha256((receipt_dir / 'kernel.log').read_bytes()).hexdigest() == receipt['kernel_log_sha256']
assert (receipt_dir / 'FiniteCube.lean').read_bytes() == (ROOT / 'research-coin/finite-cube/FiniteCube.lean').read_bytes()
old = json.loads((PACKET / 'MANIFEST.json').read_text())
old_files = {item['path']: item for item in old['files']}
paths = set(old_files)

def copy(source, rel):
    dest = OUT / rel
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, dest)
    paths.add(str(rel))

for source in receipt_dir.iterdir():
    if source.is_file():
        copy(source, PREFIX / 'research-coin/finite-cube/receipt' / source.name)
copy(receipt_dir / 'cube-check.json', PREFIX / 'research-coin/finite-cube/FiniteCube.check.json')
for source in sorted((ROOT / 'research-coin').rglob('*.md')):
    copy(source, PREFIX / source.relative_to(ROOT))

meta = {
    'schema_version': 1, 'kind': 'hosted_standalone_check_artifact_binding',
    'saved_utc': NOW, 'repository': 'tharunekam/math-work',
    'branch': 'research/math-fleet/w10', 'evidence_commit': EVIDENCE,
    'workflow': '.github/workflows/w10-mo489584-cube-check.yml',
    'run_url': RUN, 'run_id': 47267460024, 'run_attempt': 1,
    'job_id': 144821493600, 'conclusion': 'success',
    'artifact_id': 15808584230,
    'artifact_name': 'w10-mo489584-cube-' + EVIDENCE + '-1',
    'artifact_zip_bytes': 8983,
    'artifact_zip_sha256': 'b2f3e93fe069240a6b22a50dda262237fdfe44b860cf1b56d81d79506a2ac751',
    'artifact_expires_at': '2027-01-03T04:35:31Z',
    'source_sha256': receipt['source_sha256'],
    'kernel_log_sha256': receipt['kernel_log_sha256'],
    'receipt': 'receipt/cube-check.json',
    'source_byte_match_verified': True, 'kernel_log_hash_verified': True,
    'all_audited_theorems_use_only_allowed_axioms': True,
    'official_checked': False, 'root_solved': False,
    'scope': 'Finite small-subset closure and transport by disjoint equal-sum blocks; exact canonical uniqueness and positivity only. Density, growth, gap, and all-rank counting conclusions are not included in this kernel check.',
}
meta_path = PREFIX / 'research-coin/finite-cube/hosted-check.json'
(OUT / meta_path).write_text(json.dumps(meta, indent=2) + '\n')
paths.add(str(meta_path))
status = json.loads((PACKET / 'STATUS.json').read_text())
status.update({
    'updated_utc': NOW,
    'heartbeat_commit': '0308fc23d33a8f10024f67c8245a02f00ddbe47b',
    'lease_expires_at': '2026-12-04T06:04:37Z',
    'cube_lean_status': 'Passed pinned Lean4.33.1; exact source, original receipt, and raw compiler output preserved.',
    'research_frontier': 'Three standalone Lean files checked. Paper deductions give uniform all-rank bad-link bounds, critical counting asymptotics for every residue period, exact exceptional-residue lifts, and strong restrictions on primitive ternary collision fibers. The full bounded-rank contradiction remains missing.',
})
status['finite_cube'].update({
    'status': 'standalone_checked', 'run': RUN, 'evidence_commit': EVIDENCE,
    'receipt': 'research-coin/finite-cube/FiniteCube.check.json',
    'kernel_log_sha256': receipt['kernel_log_sha256'],
})
status['publication_hold_observation']['observed_utc'] = '2026-12-04T04:43:33Z'
(PACKET / 'STATUS.json').write_text(json.dumps(status, indent=2) + '\n')

current = (PACKET / 'CURRENT_FRONTIER.md').read_text()
current = current.replace('The root is still open. Both earlier standalone Lean files are checked, with exact\nreceipts preserved. The new arguments below have internal mathematical review;\nthey have not been passed through the Lean kernel or the official root checker.',
    'The root is still open. Three standalone Lean files are checked, with exact\nreceipts preserved. The finite-cube core below is now kernel checked. The density,\ncounting, analytic, and residue deductions remain paper arguments; the official\nroot checker has not accepted this target.')
current = current.replace('8496985f8a1513f41c9f242b4ac7ed44936c971d expires2026-12-04T05:43:48Z',
    '0308fc23d33a8f10024f67c8245a02f00ddbe47b expires2026-12-04T06:04:37Z')
current = current.replace('proofs. A third finite-cube formalization is in development, with no success\nasserted yet. No official_checked or publisher-ready marker is warranted.',
    'proofs. FiniteCube passed run47267460024, job144821493600, on its first run.\nBoth audited cube theorems use only propext, Classical.choice, and Quot.sound.\nIts exact receipt and raw compiler output are in research-coin/finite-cube/receipt.\nNo official_checked or publisher-ready marker is warranted for these helpers.')
current = current.replace('at03:43UTC', 'at04:43UTC')
current += '\n## Additional current reductions\n\n[Exact residue lifts](research-coin/structural/EXACT_RESIDUE_LIFTS.md) distinguishes\nmodular length from ordinary total and derives containment of the unique minimal\nexceptional word. It also reduces small residue-height cases to power-of-two\nperiods; check its stated threshold rather than assuming every period is binary.\n[Primitive fiber force](research-coin/structural/PRIMITIVE_FIBER_FORCE.md) isolates\nthe remaining rank-three collision concentration. The rank-two bad-partner note\nnow includes infinite-set dissociation and a four-payment complement-cube bound.\nThese results do not yet exclude the required large exceptional fibers.\n'
(PACKET / 'CURRENT_FRONTIER.md').write_text(current)
readme = (PACKET / 'README.md').read_text()
readme += '\n## Third pinned Lean check completed\n\n[FiniteCube.lean](research-coin/finite-cube/FiniteCube.lean) passed the pinned\n[Lean4.33.1 run](' + RUN + ') on its first attempt. The original\n[checker receipt](research-coin/finite-cube/FiniteCube.check.json), source bytes,\ncompiler log, axiom report, and dependency pins are saved together. This verifies\nfinite small-subset closure and equal-block cube transport under the original\npositivity and uniqueness definitions. It does not verify the entire target.\n'
(PACKET / 'README.md').write_text(readme)
next_text = (PACKET / 'NEXT_AGENT.md').read_text()
next_text = '''# Three checked helpers: resume here

FiniteCube passed pinned Lean4.33.1 run47267460024/job144821493600 at evidence
8b7b087283996f37a2685915c643faa034bb9b55. Its exact receipt is now preserved.
Do not rerun or change the three successful sources without a mathematical need.
Read CURRENT_FRONTIER.md, ALL_RANK_BAD_LINKS.md, EXACT_RESIDUE_LIFTS.md, and
PRIMITIVE_FIBER_FORCE.md. Continue the global contradiction; the full target is
not solved, officially checked, or publisher ready. Parent ownership remains
w10-20261204-mo489584/generation1. Refresh the live registry before any mutation.
MO238755's earlier competing upstream PR186865 remains open at04:43UTC; preserve
the existing publication hold. Do not duplicate it.

Historical checkpoints below retain their original dates and superseded status.

''' + next_text
(PACKET / 'NEXT_AGENT.md').write_text(next_text)

manifest = {'schema_version': 1, 'created_utc': old['created_utc'],
    'updated_utc': NOW, 'target': 'mo-489584', 'prior_checkpoint': EVIDENCE, 'files': []}
existing_blobs = {item['git_blob'] for item in old_files.values()}
entries = []
for rel in sorted(paths):
    data = (OUT / rel).read_bytes()
    blob = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
    manifest['files'].append({'path': rel, 'bytes': len(data),
        'sha256': hashlib.sha256(data).hexdigest(), 'git_blob': blob})
    if old_files.get(rel, {}).get('git_blob') == blob:
        continue
    entry = {'path': rel, 'mode': '100644', 'type': 'blob'}
    if blob in existing_blobs:
        entry['sha'] = blob
    else:
        entry['content'] = data.decode('utf-8')
    entries.append(entry)
text = json.dumps(manifest, indent=2) + '\n'
(PACKET / 'MANIFEST.json').write_text(text)
entries.append({'path': str(PREFIX / 'MANIFEST.json'), 'mode': '100644', 'type': 'blob', 'content': text})
(ROOT / 'coordination-20261204/cube-receipt-tree-elements.json').write_text(json.dumps(entries))
print(json.dumps({'changed_files': len(entries), 'manifest_files': len(manifest['files']),
    'new_content_bytes': sum(len(e.get('content', '').encode()) for e in entries),
    'manifest_sha256': hashlib.sha256(text.encode()).hexdigest(),
    'manifest_git_blob': hashlib.sha1(b'blob ' + str(len(text.encode())).encode() + b'\0' + text.encode()).hexdigest()}))

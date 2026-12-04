"""Snapshot the completed hosted check without changing its input or workflow."""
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
RUN_URL = 'https://github.com/tharunekam/math-work/actions/runs/47258756714'
SOURCE_SHA = '02e25576a18e231af9dfeb5d443fc657b7114665fa920840c8f2e40e7540a01c'
KERNEL_SHA = 'adfcccfbab96b8822ef3bb7a6415df01c8d586eba677d8cd8dfbe17dcd1342e4'
OLD_COMMIT = '2cfa374866277693966d4699eb545528ec7e66ff'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def write(rel, value):
    p = PACKET / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(value)

old_manifest = json.loads((PACKET / 'MANIFEST.json').read_text())
old_by_path = {item['path']: item for item in old_manifest['files']}
receipt_dir = ROOT / 'research-coin/marker-transport/receipt'
proof = (receipt_dir / 'MarkerTransport.lean').read_bytes()
assert sha(proof) == SOURCE_SHA
assert proof == (ROOT / 'research-coin/marker-transport/MarkerTransport.lean').read_bytes()
assert sha((receipt_dir / 'kernel.log').read_bytes()) == KERNEL_SHA
receipt = json.loads((receipt_dir / 'marker-check.json').read_text())
assert receipt['checked'] and receipt['axioms_allowed'] and receipt['kernel_exit_code'] == 0
assert receipt['source_sha256'] == SOURCE_SHA and receipt['kernel_log_sha256'] == KERNEL_SHA
assert receipt['official_checked'] is False and receipt['root_solved'] is False

snapshot_files = [
    'counterexamples/TWO_OFFSET_RIGIDITY.md',
    'counterexamples/THREE_SQUAREFREE_TAILS.md',
    'counterexamples/TAIL_SIGNED_DIFFERENCES.md',
    'counterexamples/TERNARY_PREDECESSOR_MODEL.md',
    'counterexamples/fixed-rank-ray-obstruction.md',
    'structural/TAIL_CORE_WINDOWS.md',
    'structural/SEPARATED_THREE_BASIS.md',
    'structural/verify_separated_three_basis.py',
    'marker-transport/marker-propagation.md',
]
for name in snapshot_files:
    source = ROOT / 'research-coin' / name
    target = PACKET / 'research-coin' / name
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)
for source in receipt_dir.iterdir():
    if source.is_file():
        target = PACKET / 'research-coin/marker-transport/receipt' / source.name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
shutil.copyfile(receipt_dir / 'marker-check.json', PACKET / 'research-coin/marker-transport/MarkerTransport.check.json')

metadata = {
    'schema_version': 1, 'kind': 'hosted_standalone_check_artifact_binding',
    'saved_utc': NOW, 'repository': 'tharunekam/math-work',
    'branch': 'research/math-fleet/w10', 'evidence_commit': OLD_COMMIT,
    'workflow': '.github/workflows/w10-mo489584-marker-check.yml',
    'run_url': RUN_URL, 'run_id': 47258756714, 'run_attempt': 1,
    'job_id': 144792663182, 'conclusion': 'success',
    'artifact_id': 15806030414,
    'artifact_name': 'w10-mo489584-marker-' + OLD_COMMIT + '-1',
    'artifact_zip_bytes': 19409,
    'artifact_zip_sha256': '5eb42f61dd3a180b151bddf167371660b7ff1c46fd6b6369dd70406745b90ce0',
    'artifact_expires_at': '2027-01-03',
    'source_sha256': SOURCE_SHA, 'kernel_log_sha256': KERNEL_SHA,
    'receipt': 'receipt/marker-check.json',
    'source_byte_match_verified': True, 'kernel_log_hash_verified': True,
    'all_three_audited_theorems_use_only_allowed_axioms': True,
    'official_checked': False, 'root_solved': False,
    'scope': 'Three marker transport lemmas only. This is not an official checker acceptance of MO489584.',
}
write('research-coin/marker-transport/hosted-check.json', json.dumps(metadata, indent=2) + '\n')

status_path = PACKET / 'STATUS.json'
status = json.loads(status_path.read_text())
status.update({
    'updated_utc': NOW, 'stage': 'research_standalone_lemmas_checked',
    'new_lean_verification': 'Passed pinned Lean4.33.1 kernel check; exact source, compiler log and axiom reports saved beside the proof.',
    'new_lean_receipt': 'research-coin/marker-transport/MarkerTransport.check.json',
    'new_lean_kernel_log_sha256': KERNEL_SHA,
    'new_lean_run': RUN_URL, 'new_lean_evidence_commit': OLD_COMMIT,
    'research_frontier': 'Global UniqueSSR at completely disjoint rank-three replacements; uniform pair links and exact binary core windows. Existing difference-at-a-denomination rigidity is being formalized; it is not claimed as a new paper result.',
    'standalone_checked': True,
})
status_path.write_text(json.dumps(status, indent=2) + '\n')

readme = (PACKET / 'README.md').read_text()
readme = readme.replace('Its pinned hosted check is requested by this checkpoint;\nno successful result is asserted before the job finishes.',
    'Its pinned hosted check [passed](' + RUN_URL + ') at 03:24UTC on December4.\nThe exact source, original compiler output, dependency pins and three allowed-axiom\nreports are saved in [the receipt directory](research-coin/marker-transport/receipt/).\nThe source hash is `'+SOURCE_SHA+'`.\nThis is a standalone lemma check; the root remains unsolved.')
readme += '\n## Additional reviewed research snapshots\n\nThe [squarefree tail note](research-coin/counterexamples/THREE_SQUAREFREE_TAILS.md)\nand [signed tail differences](research-coin/counterexamples/TAIL_SIGNED_DIFFERENCES.md)\nrecord consequences of genuine global uniqueness and delimit their quantifiers.\nThe [separated order-three basis](research-coin/structural/SEPARATED_THREE_BASIS.md)\nrefutes a proposed additive shortcut, with a reproducible finite verifier. It fails\nglobal UniqueSSR and is not a counterexample to the original problem. These papers\nare research arguments, not Lean-checked root proofs.\n'
(PACKET / 'README.md').write_text(readme)

next_text = (PACKET / 'NEXT_AGENT.md').read_text()
next_text = next_text.replace('3. Track the one hosted marker job generated by this checkpoint. On failure, inspect\n   actual compiler output and repair only the current source/workflow. On success,\n   save the exact source, complete log, axiom report and byte-bound receipt here.\n   A standalone check does not establish official_checked for the root.',
    '3. The marker extension already passed the pinned hosted job47258756714, job144792663182\n   at evidence commit'+OLD_COMMIT+'. Read\n   research-coin/marker-transport/MarkerTransport.check.json and hosted-check.json.\n   The exact source and full kernel output are saved; do not repeat this check unless\n   the proof changes. A standalone check does not establish official_checked for the root.')
next_text += '\nNew research focus: combine the uniform rank-two link covering condition with\nglobal UniqueSSR and the existing rule that a denomination occurs as a positive\ncoin difference at most once. The latter is also present in the public brief;\ncredit its source, and describe any new Lean file as formalization. Auxiliary\ncountermodels are frozen; do not spend a new session rebuilding them.\n'
(PACKET / 'NEXT_AGENT.md').write_text(next_text)

paths = set(old_by_path)
for p in PACKET.rglob('*'):
    if p.is_file() and p.name != 'MANIFEST.json':
        paths.add(str(p.relative_to(OUT)))
manifest = {'schema_version': 1, 'created_utc': old_manifest['created_utc'],
            'updated_utc': NOW, 'target': 'mo-489584', 'prior_checkpoint': OLD_COMMIT, 'files': []}
entries = []
existing_blobs = {x['git_blob'] for x in old_by_path.values()}
for rel in sorted(paths):
    data = (OUT / rel).read_bytes()
    git_blob = blob(data)
    item = {'path': rel, 'bytes': len(data), 'sha256': sha(data), 'git_blob': git_blob}
    manifest['files'].append(item)
    if old_by_path.get(rel, {}).get('git_blob') == git_blob:
        continue
    entry = {'path': rel, 'mode': '100644', 'type': 'blob'}
    if git_blob in existing_blobs:
        entry['sha'] = git_blob
    else:
        entry['content'] = data.decode('utf-8')
    entries.append(entry)
manifest_text = json.dumps(manifest, indent=2) + '\n'
(PACKET / 'MANIFEST.json').write_text(manifest_text)
entries.append({'path': str(PREFIX / 'MANIFEST.json'), 'mode': '100644', 'type': 'blob', 'content': manifest_text})
(ROOT / 'coordination-20261204/coin-receipt-tree-elements.json').write_text(json.dumps(entries))
print(json.dumps({'changed_files': len(entries), 'manifest_files': len(manifest['files']),
                  'new_content_bytes': sum(len(e.get('content', '').encode()) for e in entries),
                  'manifest_sha256': sha(manifest_text.encode()), 'manifest_git_blob': blob(manifest_text.encode())}))

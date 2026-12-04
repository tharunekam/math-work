"""Save the second actual pinned check and snapshot reviewed paper progress."""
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
EVIDENCE = '04df9b1ff9a814f130fb757a24a625d299c73c53'
RUN = 'https://github.com/tharunekam/math-work/actions/runs/47261346007'
receipt_dir = ROOT / 'research-coin/denomination-mates/receipt'
receipt = json.loads((receipt_dir / 'mates-check.json').read_text())
assert receipt['checked'] and receipt['axioms_allowed'] and receipt['kernel_exit_code'] == 0
assert receipt['official_checked'] is False and receipt['root_solved'] is False
assert hashlib.sha256((receipt_dir / 'DenominationMates.lean').read_bytes()).hexdigest() == receipt['source_sha256']
assert hashlib.sha256((receipt_dir / 'kernel.log').read_bytes()).hexdigest() == receipt['kernel_log_sha256']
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
        copy(source, PREFIX / 'research-coin/denomination-mates/receipt' / source.name)
copy(receipt_dir / 'mates-check.json', PREFIX / 'research-coin/denomination-mates/DenominationMates.check.json')
for rel in ['denomination-mates/mates-and-links.md',
            'counterexamples/LINK_TRANSPORT.md',
            'counterexamples/THREE_SQUAREFREE_TAILS.md',
            'structural/FOUR_COIN_SHADOW.md',
            'marker-transport/odd-period-residue-masks.md']:
    copy(ROOT / 'research-coin' / rel, PREFIX / 'research-coin' / rel)

meta = {
    'schema_version': 1, 'kind': 'hosted_standalone_check_artifact_binding',
    'saved_utc': NOW, 'repository': 'tharunekam/math-work',
    'branch': 'research/math-fleet/w10', 'evidence_commit': EVIDENCE,
    'workflow': '.github/workflows/w10-mo489584-mates-check.yml',
    'run_url': RUN, 'run_id': 47261346007, 'run_attempt': 1,
    'job_id': 144801270387, 'conclusion': 'success',
    'artifact_id': 15806124275,
    'artifact_name': 'w10-mo489584-mates-' + EVIDENCE + '-1',
    'artifact_zip_bytes': 9107,
    'artifact_zip_sha256': 'b12b8978da80eb1d3a806d82e0db732d6202b0c4f9160c158b0a80af5f46810a',
    'artifact_expires_at': '2027-01-03T03:45:41Z',
    'source_sha256': receipt['source_sha256'],
    'kernel_log_sha256': receipt['kernel_log_sha256'],
    'receipt': 'receipt/mates-check.json',
    'source_byte_match_verified': True, 'kernel_log_hash_verified': True,
    'all_three_audited_theorems_use_only_allowed_axioms': True,
    'official_checked': False, 'root_solved': False,
    'scope': 'Direct formalization of existing denomination-mate rigidity under the original positivity, gap, and UniqueSSR assumptions. No doubling-growth hypothesis is required for this helper.',
}
meta_path = PREFIX / 'research-coin/denomination-mates/hosted-check.json'
(OUT / meta_path).write_text(json.dumps(meta, indent=2) + '\n')
paths.add(str(meta_path))
status = json.loads((PACKET / 'STATUS.json').read_text())
status['updated_utc'] = NOW
status['denomination_mates'].update({'status': 'standalone_checked',
    'run': RUN, 'evidence_commit': EVIDENCE,
    'receipt': 'research-coin/denomination-mates/DenominationMates.check.json',
    'kernel_log_sha256': receipt['kernel_log_sha256']})
status['research_frontier'] = 'Both standalone Lean helpers checked. New paper deductions: all-scale squarefree rank-three density, uniform finite completion pools, primitive collision link monotonicity, singleton persistence, and two-of-three shadow. The full bounded-rank implication, including arbitrary H and residue periods, remains open.'
status['publication_hold_observation']['observed_utc'] = '2026-12-04T03:43:00Z'
(PACKET / 'STATUS.json').write_text(json.dumps(status, indent=2) + '\n')
readme = (PACKET / 'README.md').read_text()
readme = readme.replace('The separate pinned\nhosted check is pending for this file.',
    'The separate pinned\n[hosted check](' + RUN + ') passed on December4 at 03:45UTC.\nThe exact source, original receipt and raw compiler output are saved [beside it](research-coin/denomination-mates/receipt/).')
readme += '\n## Current mathematical frontier\n\nThe [mate and counting note](research-coin/denomination-mates/mates-and-links.md)\nremoves the previous subsequence restriction: in the period-one, eventual-rank-three\nbranch, canonical squarefree triples have density one along all scales.\n[Link transport](research-coin/counterexamples/LINK_TRANSPORT.md) gives uniform finite\ncompletion pools, exact link propagation through primitive collisions, and a bound\non consecutive singleton-link events. [The four-coin shadow](research-coin/structural/FOUR_COIN_SHADOW.md)\nconnects pair extensions to actual optimizer intersections under translation.\n[Odd-period masks](research-coin/marker-transport/odd-period-residue-masks.md)\nstrengthens necessary residue-count constraints. All these later deductions are\npaper arguments, with their prerequisites and remaining gaps stated. Neither\nthe rank-three branch nor the full root has been closed.\n'
(PACKET / 'README.md').write_text(readme)
next_text = (PACKET / 'NEXT_AGENT.md').read_text()
next_text += '\nThe denomination-mates file also passed pinned Lean4.33.1 at evidence commit\n' + EVIDENCE + ', run47261346007, job144801270387.\nIts original source and receipt are now saved; no retry is needed. Read the latest\nmates-and-links.md, LINK_TRANSPORT.md and FOUR_COIN_SHADOW.md before continuing.\nThe all-X squarefree estimate strengthens the earlier subsequence notes. New\nfinite pools are uniform over canonical pairs but do not assert that one typical\ntriple hits every link simultaneously. Preserve that quantifier distinction.\nParent ownership is still run w10-20261204-mo489584/generation1; the latest verified\nheartbeat b3d84fa81b3c438f04717e5dacadc00d66229cec expires05:12:38UTC. Refresh live\nstate before taking any action. The last publication hold check (03:43UTC) still\nfinds upstream PR186865 open at its old head.\n'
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
(ROOT / 'coordination-20261204/mates-receipt-tree-elements.json').write_text(json.dumps(entries))
print(json.dumps({'changed_files': len(entries), 'manifest_files': len(manifest['files']),
    'new_content_bytes': sum(len(e.get('content', '').encode()) for e in entries),
    'manifest_sha256': hashlib.sha256(text.encode()).hexdigest(),
    'manifest_git_blob': hashlib.sha1(b'blob ' + str(len(text.encode())).encode() + b'\0' + text.encode()).hexdigest()}))

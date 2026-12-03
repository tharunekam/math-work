from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import subprocess

root = Path(__file__).resolve().parent.parent
prefix = 'research/math-fleet/workers/w07/runs/20261203-ad14137b6ce1-prize-research/'
state = json.loads((root / 'coordination/checkpoint2-state.json').read_text())
claim_path = root / 'research126/claim-receipt.json'
claim = json.loads(claim_path.read_text())
claim.update(fleet_heartbeat_commit=state['ownership_fence']['control_last_heartbeat_commit'],
             fleet_heartbeat_at=state['ownership_fence']['heartbeat_at'],
             fleet_heartbeat_revision=1411)
claim['left_to_solve'] = state['external_site_claim']
claim['root_proof_status'] = 'not_proved_or_refuted'
claim_path.write_text(json.dumps(claim, indent=2) + '\n')

paths = sorted(p for directory in ['research126', 'review552']
               for p in (root / directory).rglob('*')
               if p.is_file() and p.suffix in {'.md', '.json', '.lean', '.py', '.cpp', '.txt'})
paths += [root / 'coordination/prepare-heartbeat.py', Path(__file__).resolve()]
entries = []
manifest = []
for path in paths:
    data = path.read_bytes()
    relative = str(path.relative_to(root))
    text = data.decode('utf-8')
    entries.append({'path': prefix + relative, 'mode': '100644', 'type': 'blob', 'content': text})
    manifest.append({'path': relative, 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()})
manifest_data = {'schema_version': 1, 'checkpoint': 2, 'created_at': datetime.now(timezone.utc).isoformat(),
                 'prior_checkpoint': '1c8dea33e5359ef09cb80c1049dc2b361b7c2349',
                 'scope': 'Files updated or added at checkpoint 2. Earlier unchanged scouting/runtime files remain in the base tree and original manifest.',
                 'files': manifest}
manifest_content = json.dumps(manifest_data, indent=2) + '\n'
(root / 'coordination/checkpoint2-manifest.json').write_text(manifest_content)
entries.append({'path': prefix + 'MANIFEST-checkpoint2.json', 'mode': '100644', 'type': 'blob', 'content': manifest_content})
entries.append({'path': 'research/math-fleet/workers/w07/STATE.json', 'mode': '100644', 'type': 'blob',
                'content': json.dumps(state, indent=2) + '\n'})
head_tree = subprocess.check_output(['git', '-C', str(root / 'coordination/repo'), 'log', '-1',
                                    '--format=%H %T', 'refs/remotes/fleet/w07'], text=True).split()
result = {'head': head_tree[0], 'tree': head_tree[1], 'entries': entries, 'manifest': manifest_data}
(root / 'coordination/checkpoint2-package.json').write_text(json.dumps(result))
print(json.dumps(result))

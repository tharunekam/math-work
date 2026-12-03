from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import subprocess
import sys

root = Path(__file__).resolve().parent.parent
number = int(sys.argv[1])
prefix = 'research/math-fleet/workers/w07/runs/20261203-ad14137b6ce1-prize-research/'
state = json.loads((root / f'coordination/checkpoint{number}-state.json').read_text())
claim_path = root / 'research126/claim-receipt.json'
claim = json.loads(claim_path.read_text())
fence = state['ownership_fence']
claim.update(fleet_heartbeat_commit=fence['control_last_heartbeat_commit'],
             fleet_heartbeat_at=fence['heartbeat_at'],
             fleet_heartbeat_revision=fence['control_revision'])
claim['left_to_solve'] = state['external_site_claim']
claim['root_proof_status'] = 'not_proved_or_refuted'
claim['fleet_release'] = state.get('worker_release', {})
if state.get('prize_audit'):
    claim['bounty']['payment_currency'] = state['prize_audit']['payout_currency']
    claim['bounty']['direct_usd_cash_offer'] = state['prize_audit']['direct_usd_cash_offer']
claim_path.write_text(json.dumps(claim, indent=2) + '\n')
paths = sorted(p for directory in ['research126', 'review552']
               for p in (root / directory).rglob('*')
               if p.is_file() and p.suffix in {'.md', '.json', '.jsonl', '.lean', '.py', '.cpp', '.txt'})
paths += [root / 'coordination/prepare-heartbeat.py',
          root / 'coordination/prepare-owned-action.py', Path(__file__).resolve()]
entries, manifest = [], []
for path in paths:
    data = path.read_bytes()
    relative = str(path.relative_to(root))
    entries.append({'path': prefix + relative, 'mode': '100644', 'type': 'blob',
                    'content': data.decode('utf-8')})
    manifest.append({'path': relative, 'bytes': len(data),
                     'sha256': hashlib.sha256(data).hexdigest()})
data = {'schema_version': 1, 'checkpoint': number,
        'created_at': datetime.now(timezone.utc).isoformat(),
        'prior_checkpoint': state['source_checkpoint'],
        'scope': 'Snapshot of current research126/review552 text artifacts and coordination helpers. Earlier unchanged scouting/runtime files remain in the base tree.',
        'files': manifest}
content = json.dumps(data, indent=2) + '\n'
(root / f'coordination/checkpoint{number}-manifest.json').write_text(content)
entries.append({'path': prefix + f'MANIFEST-checkpoint{number}.json', 'mode': '100644',
                'type': 'blob', 'content': content})
entries.append({'path': 'research/math-fleet/workers/w07/STATE.json', 'mode': '100644',
                'type': 'blob', 'content': json.dumps(state, indent=2) + '\n'})
head, tree = subprocess.check_output(['git', '-C', str(root / 'coordination/repo'),
    'log', '-1', '--format=%H %T', 'refs/remotes/fleet/w07'], text=True).split()
result = {'head': head, 'tree': tree, 'entries': entries, 'manifest': data}
(root / f'coordination/checkpoint{number}-package.json').write_text(json.dumps(result))
print(json.dumps(result))

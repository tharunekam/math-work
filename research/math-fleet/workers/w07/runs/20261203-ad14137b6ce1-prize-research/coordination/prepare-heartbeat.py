from datetime import datetime, timezone
from pathlib import Path
import json
import subprocess

p = Path(__file__).resolve().parent
repo = p / 'repo'

def git(*args):
    return subprocess.check_output(['git', '-C', str(repo), *args], text=True).strip()

subprocess.run(['git', '-C', str(repo), 'fetch', '--quiet', '--no-tags', '--depth=1',
                '--filter=blob:none', 'https://github.com/tharunekam/math-work.git',
                '+refs/heads/math-fleet-control:refs/remotes/fleet/control'], check=True)
head = git('rev-parse', 'refs/remotes/fleet/control')
tree = git('rev-parse', head + '^{tree}')
blob = git('rev-parse', head + ':research/math-fleet/CONTROL.json')
(p / 'CONTROL.json').write_bytes(subprocess.check_output(
    ['git', '-C', str(repo), 'show', head + ':research/math-fleet/CONTROL.json']))
action = {'op': 'heartbeat', 'worker': 'w07',
          'run_id': 'w07-ad14137b6ce1-20261203-prize-research',
          'worker_generation': 18, 'target_generation': 1,
          'target': 'Erdos126.erdos_126.variants.isLittleO',
          'now': datetime.now(timezone.utc).isoformat()}
(p / 'action.json').write_text(json.dumps(action))
common = ['--state', str(p / 'CONTROL.json'), '--blob-sha', blob, '--head-sha', head]
subprocess.run(['python3', str(p / 'coordination.py'), 'plan', *common,
                '--action', str(p / 'action.json'), '--output', str(p / 'proposal.json')],
               check=True, stdout=subprocess.DEVNULL)
verification = subprocess.check_output(
    ['python3', str(p / 'coordination.py'), 'verify-proposal', *common,
     '--proposal', str(p / 'proposal.json')], text=True)
result = {'head': head, 'tree': tree, 'blob': blob,
          'verification': json.loads(verification),
          'proposal': json.loads((p / 'proposal.json').read_text())}
(p / 'prepared-heartbeat.json').write_text(json.dumps(result))
result['proposal'].pop('proposed_state', None)
print(json.dumps(result))

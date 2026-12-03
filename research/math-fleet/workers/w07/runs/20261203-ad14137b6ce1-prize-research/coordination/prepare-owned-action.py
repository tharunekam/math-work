"""Prepare an ordinary verified fleet transition for this run; never publish it."""
from datetime import datetime, timezone
from pathlib import Path
import json
import subprocess
import sys

p = Path(__file__).resolve().parent
repo = p / 'repo'
action = json.loads(Path(sys.argv[1]).read_text())
assert action['op'] in {'heartbeat', 'record', 'finish'}
assert action['worker'] == 'w07'
assert action['run_id'] == 'w07-ad14137b6ce1-20261203-prize-research'
assert action['worker_generation'] == 18
assert action['target_generation'] == 1
assert action['target'] == 'Erdos126.erdos_126.variants.isLittleO'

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
action['now'] = datetime.now(timezone.utc).isoformat()
action_path = p / 'owned-action-current.json'
proposal_path = p / 'owned-proposal.json'
action_path.write_text(json.dumps(action))
common = ['--state', str(p / 'CONTROL.json'), '--blob-sha', blob, '--head-sha', head]
subprocess.run(['python3', str(p / 'coordination.py'), 'plan', *common,
                '--action', str(action_path), '--output', str(proposal_path)],
               check=True, stdout=subprocess.DEVNULL)
verification = subprocess.check_output(
    ['python3', str(p / 'coordination.py'), 'verify-proposal', *common,
     '--proposal', str(proposal_path)], text=True)
result = {'head': head, 'tree': tree, 'blob': blob,
          'action': action, 'verification': json.loads(verification),
          'proposal': json.loads(proposal_path.read_text())}
(p / 'prepared-owned-action.json').write_text(json.dumps(result))
result['proposal'].pop('proposed_state', None)
print(json.dumps(result))

"""Run the unchanged fleet planner against one immutable public snapshot."""
import argparse
import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import urllib.request

p = argparse.ArgumentParser()
p.add_argument('--head', required=True)
p.add_argument('--blob', required=True)
p.add_argument('--action-json', required=True)
p.add_argument('--tag', required=True)
a = p.parse_args()
root = Path(__file__).resolve().parent
folder = root / 'control-receipts' / a.tag
folder.mkdir(parents=True, exist_ok=False)
url = ('https://raw.githubusercontent.com/tharunekam/math-work/' + a.head +
       '/research/math-fleet/CONTROL.json')
with urllib.request.urlopen(url, timeout=45) as response:
    raw = response.read()
actual = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
assert actual == a.blob, (actual, a.blob)
(folder / 'snapshot.json').write_bytes(raw)
action = json.loads(a.action_json)
action['now'] = datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
(folder / 'action.json').write_text(json.dumps(action, indent=2) + '\n')
common = ['--state', str(folder / 'snapshot.json'), '--blob-sha', a.blob,
          '--head-sha', a.head]
commands = [
    ['python', str(root / 'coordination.py'), 'plan', *common, '--action',
     str(folder / 'action.json'), '--output', str(folder / 'proposal.json')],
    ['python', str(root / 'coordination.py'), 'verify-proposal', *common,
     '--proposal', str(folder / 'proposal.json')],
]
receipts = []
for index, command in enumerate(commands):
    result = subprocess.run(command, text=True, capture_output=True)
    (folder / f'planner-{index}.log').write_text(result.stdout + result.stderr)
    receipts.append({'command': command, 'exit_code': result.returncode})
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
(folder / 'commands.json').write_text(json.dumps(receipts, indent=2) + '\n')
proposal = json.loads((folder / 'proposal.json').read_text())
(folder / 'proposed-content.txt').write_text(proposal['proposed_content'])
print(json.dumps({'result': proposal['result'], 'confirmation': proposal['confirmation'],
                  'content_chars': len(proposal['proposed_content']), 'folder': str(folder)}))

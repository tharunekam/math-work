"""Use a fetched immutable CONTROL blob with the original guarded coordinator.

This replaces only the Git transport read. The original plan, verify-proposal,
content digest and remote expected-head compare-and-swap are all retained.
"""
import datetime
import difflib
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent.parent
out = root / 'coordination'
head, blob, tree = sys.argv[1:4]
action = json.loads(sys.argv[4])
action['now'] = datetime.datetime.now(datetime.timezone.utc).isoformat().replace('+00:00', 'Z')
raw = (out / 'fast-snapshot.json').read_text()
b = raw.encode()
assert hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest() == blob
(out / 'fast-action.json').write_text(json.dumps(action))
base = ['python3', str(root / 'fleet-control/research/math-fleet/tools/coordination.py')]
args = ['--state', str(out / 'fast-snapshot.json'), '--blob-sha', blob, '--head-sha', head]
subprocess.run(base + ['plan'] + args + ['--action', str(out / 'fast-action.json'),
               '--output', str(out / 'fast-proposal.json')], check=True, capture_output=True)
subprocess.run(base + ['verify-proposal'] + args + ['--proposal', str(out / 'fast-proposal.json')],
               check=True, capture_output=True)
p = json.loads((out / 'fast-proposal.json').read_text())
before, after = raw.splitlines(keepends=True), p['proposed_content'].splitlines(keepends=True)
offsets = [0]
for line in before:
    offsets.append(offsets[-1] + len(line))
edits = []
for tag, i, j, a, b in difflib.SequenceMatcher(None, before, after, autojunk=False).get_opcodes():
    if tag != 'equal':
        edits.append({'start': offsets[i], 'end': offsets[j], 'text': ''.join(after[a:b])})
p.pop('proposed_state')
p.pop('proposed_content')
p.update(base_tree=tree, edits=edits, verified=True)
(out / 'fast-delta.json').write_text(json.dumps(p))
print(json.dumps(p))

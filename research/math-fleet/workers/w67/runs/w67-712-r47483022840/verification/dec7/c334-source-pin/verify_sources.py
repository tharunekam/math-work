"""Verify source hashes against the immutable GitHub commit and every tree link."""
from pathlib import Path
from hashlib import sha1
import json

root = Path(__file__).resolve().parents[1]
out = root / 'pin334'
provenance = json.loads((out / 'github-trees.json').read_text())
commit = provenance['commit']
assert commit['sha'] == 'c4a581a7b8b40d4de229da516ef7421aec730686'
trees = {tree['sha']: tree for tree in provenance['trees']}

def git_hash(kind, content):
    return sha1(kind.encode() + b' ' + str(len(content)).encode() + b'\0' + content).hexdigest()

for tree in trees.values():
    assert not tree['truncated']
    entries = sorted(tree['tree'], key=lambda item: (item['path'] + ('/' if item['type'] == 'tree' else '')).encode())
    raw = b''.join(item['mode'].lstrip('0').encode() + b' ' + item['path'].encode() + b'\0' + bytes.fromhex(item['sha']) for item in entries)
    assert git_hash('tree', raw) == tree['sha']

prefix = 'research/math-fleet/workers/w67/runs/w67-712-r47483022840'
manifest = json.loads((root / 'kernel-334-packet.json').read_text())
receipts = json.loads((root / 'kernel-334-receipts.json').read_text())
files = []
for item, receipt in zip([row for row in manifest if row['path'].endswith('.lean')], receipts, strict=True):
    relative = item['path'].removeprefix('src/')
    destination = prefix + '/' + relative
    current = commit['tree']['sha']
    for component in destination.split('/'):
        current = next(entry['sha'] for entry in trees[current]['tree'] if entry['path'] == component)
    source = root / item['path']
    actual = git_hash('blob', source.read_bytes())
    assert current == actual == item['sha'] == receipt['source_git_blob']
    assert receipt['lean_git'] == '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
    assert receipt['exit_status'] == 0 and not receipt['stderr']
    files.append(dict(path=destination, source_git_blob=actual))
result = dict(commit=commit['sha'], tree=commit['tree']['sha'],
              verified_tree_objects=len(trees), verified_sources=len(files),
              original_kernel_receipt_git_blob=git_hash('blob', (root / 'kernel-334-receipts.json').read_bytes()),
              files=files)
(out / 'source-pin-receipt.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({key: value for key, value in result.items() if key != 'files'}, sort_keys=True))

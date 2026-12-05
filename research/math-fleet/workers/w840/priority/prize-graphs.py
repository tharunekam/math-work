"""Audit which registered children of the rational weak BSD and Hodge statements already have canonical proofs."""
from collections import Counter, defaultdict
from datetime import datetime, timezone
from hashlib import sha1, sha256
from pathlib import Path
import json
import re
import subprocess
import sys

checkout, output = map(Path, sys.argv[1:])
roots = ['WeierstrassCurve.Affine.Rat.weakBSD', 'wp-hodge-conjecture']

def git(*args):
    return subprocess.check_output(['git', '-C', str(checkout), *args])

commit = git('rev-parse', 'HEAD').decode().strip()
files = {}
for line in git('ls-tree', '-r', 'HEAD', '--', 'reductions', 'proofs').decode().splitlines():
    header, path = line.split('\t')
    stem = Path(path).stem
    if any(stem == root or stem.startswith(root + '.') for root in roots):
        data = (checkout / path).read_bytes()
        expected = header.split()[2]
        assert sha1(f'blob {len(data)}\0'.encode() + data).hexdigest() == expected, path
        files[path] = {'blob': expected, 'sha256': sha256(data).hexdigest(), 'bytes': len(data)}

alternatives = defaultdict(list)
reductions = {}
solutions = {}
unknown = []
for path, fingerprint in files.items():
    stem = Path(path).stem
    text = (checkout / path).read_text()
    if path.startswith('proofs/'):
        decl = re.search(r'(?m)^\s*(?:theorem|lemma)\s+(?:_root_\.)?OMA\.(solution|disproof)\b', text)
        if decl: solutions[stem] = {'file': path, 'declaration': decl[1], **fingerprint}
        else: unknown.append(path)
        continue
    parent, index = stem.rsplit('.', 1)
    assert re.fullmatch(r'R[1-9]\d*', index)
    hypotheses = re.findall(r'(?m)^\s*(?:noncomputable\s+)?def\s+(H[1-9]\d*)\s*:\s*Prop\b', text)
    signature = re.search(r'(?m)^\s*theorem\s+main\s*:\s*((?:H[1-9]\d*\s*(?:→|->)\s*)+)', text)
    order = re.findall(r'H[1-9]\d*', signature[1]) if signature else []
    if not order or order != hypotheses or len(order) != len(set(order)):
        unknown.append(path)
    children = [stem + '.' + h for h in order] if path not in unknown else None
    reductions[stem] = {'file': path, 'children': children, **fingerprint}
    alternatives[parent].append(stem)

closed, frontier = {}, {}
def visit(target):
    if target in closed: return True
    if target in frontier: return False
    if target in solutions and solutions[target]['declaration'] == 'solution':
        closed[target] = {'direct_file': solutions[target]['file']}
        return True
    methods = {}
    for method in sorted(alternatives[target]):
        children = reductions[method]['children']
        if children is None:
            methods[method] = {'unparsed_reducer': True}
            continue
        missing = [child for child in children if not visit(child)]
        methods[method] = {'children': children, 'without_complete_subtree': missing}
        if not missing and target not in closed:
            closed[target] = {'reduction': method, 'children': children}
    if target in closed: return True
    frontier[target] = methods
    return False

summary = {}
for root in roots:
    complete = visit(root)
    relevant = lambda name: name == root or name.startswith(root + '.')
    leaves = sorted(name for name in frontier if relevant(name) and not alternatives[name])
    summary[root] = {
        'complete_derivation_found': complete,
        'registered_reducers_at_root': sorted(alternatives[root]),
        'closed_subtargets_visited': sum(relevant(name) for name in closed),
        'open_leaves_by_physical_files': leaves,
        'physical_files': dict(Counter(p.split('/')[0] for p in files if relevant(Path(p).stem))),
        'unparsed_files': [p for p in unknown if relevant(Path(p).stem)],
    }
result = {'canonical': commit, 'checked_at': datetime.now(timezone.utc).isoformat(), 'scope': 'Read-only canonical source coverage for prize deconfliction. A complete derivation uses an existing OMA.solution or a merged reducer whose every declared hypothesis has a complete derivation. No new proof or formal verification is claimed by this audit.', 'summary': summary, 'reductions': reductions, 'solutions': solutions, 'closed': closed, 'frontier': frontier}
output.parent.mkdir(parents=True,exist_ok=True)
output.write_text(json.dumps(result, indent=2) + '\n')
for root, record in summary.items():
    print(root,record['complete_derivation_found'],record['physical_files'],len(record['open_leaves_by_physical_files']),len(record['unparsed_files']))

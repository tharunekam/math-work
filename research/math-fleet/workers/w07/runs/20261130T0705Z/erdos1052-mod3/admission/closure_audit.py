"""Conservative closure audit using observed child indices as arity lower bounds.

This over-approximates registry closure because accepted reductions require at
least two ordered hypotheses and every actual child exists in the parent. Actual
arities replace that permissive assumption
only after the exact source is fetched. No unknown source yields a positive
non-closure certificate by itself.
"""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent
TARGET = 'Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R3.H1'
paths = json.loads((ROOT / 'baseline_paths.json').read_text())
proofs = {p[len('proofs/'):-5] for p in paths if p.startswith('proofs/')}
reds = {p[len('reductions/'):-5] for p in paths if p.startswith('reductions/')}
lower = {rid: 2 for rid in reds}
for path in paths:
    target = path.split('/', 1)[1][:-5]
    for m in re.finditer(r'\.H([1-4])(?=\.|$)', target):
        rid = target[:m.start()]
        if rid in lower:
            lower[rid] = max(lower[rid], int(m.group(1)))
arity = {}
for rid in reds:
    p = ROOT / 'sources' / 'reductions' / (rid + '.lean')
    if p.exists():
        hs = [int(x) for x in re.findall(r'^def\s+H([1-4])\s*:\s*Prop\s*:=', p.read_text(), re.M)]
        assert hs == list(range(1, len(hs) + 1)) and 2 <= len(hs) <= 4, (rid, hs)
        arity[rid] = len(hs)
closed = set(proofs)
via = {}
for rid in sorted(reds, key=lambda x: (-len(x.split('.')), x)):
    hs = [rid + '.H' + str(i) for i in range(1, arity.get(rid, lower[rid]) + 1)]
    if all(h in closed for h in hs):
        parent = rid.rsplit('.', 1)[0]
        closed.add(parent)
        via.setdefault(parent, rid)
ancestors = ['.'.join(TARGET.split('.')[:i]) for i in range(2, len(TARGET.split('.')) + 1, 2)]
need = set()
def inspect(target):
    if target in proofs or target not in closed:
        return
    rid = via[target]
    if rid not in arity:
        need.add('reductions/' + rid + '.lean')
        return
    for i in range(1, arity[rid] + 1):
        inspect(rid + '.H' + str(i))
for target in ancestors:
    inspect(target)
result = {
    'method': 'Over-approximate closure using max(2, highest observed child index) for unfetched accepted reductions; actual source arities for fetched files.',
    'target': TARGET,
    'proof_count': len(proofs), 'reduction_count': len(reds), 'source_arity_count': len(arity),
    'ancestors': {a: {'direct_proof': a in proofs, 'closed_in_overapproximation': a in closed, 'via': via.get(a)} for a in ancestors},
    'frontier': sorted(need),
    'nonclosure_certified': all(a not in closed for a in ancestors),
}
(ROOT / 'closure_progress.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result))

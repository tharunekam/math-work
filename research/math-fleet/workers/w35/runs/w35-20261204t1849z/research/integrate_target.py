"""Assemble the exact H1 work-in-progress without changing helper proofs.

Only resource-option scope changes during assembly; frozen helper files remain
unchanged. The resulting target is explicitly incomplete until all cases close.
"""
from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
target = root / 'Target.lean'
previous = target.read_text()
marker = '\nset_option maxRecDepth 200000 in\nset_option maxHeartbeats 8000000 in\ntheorem OMA.solution'
suffix = previous[previous.rindex(marker):]
suffix = suffix.replace('  · -- Remaining case q = 7841.\n    sorry\n',
                        '  · exact OMA.W35.w35_k_q7841 hP h5P E hD\n')
for q in (7561, 7817, 9497):
    suffix = suffix.replace(f'  · -- Remaining case q = {q}.\n    sorry\n',
                            f'  · exact w35_direct_{q}_elim hx hd\n')
source_records = []
bodies = []
for q in (7841, 7873, 8513, 8761, 9433, 9473, 9833):
    path = root / f'Chain{q}.lean'
    original = path.read_text()
    globals_ = re.findall(r'^set_option (maxRecDepth|maxHeartbeats) ([0-9]+)\s*$', original, re.M)
    body = re.sub(r'^import [^\n]+\n', '', original, count=1)
    body = re.sub(r'^set_option (maxRecDepth|maxHeartbeats) ([0-9]+)\s*$', '', body, flags=re.M)
    if globals_:
        prefix = ''.join(f'set_option {name} {value} in\n' for name, value in globals_)
        body = re.sub(r'^(?=(?:theorem|lemma)\s)', lambda _: prefix, body, flags=re.M)
    bodies.append(body.strip() + '\n')
    source_records.append({'q': q, 'path': path.name, 'sha256': hashlib.sha256(original.encode()).hexdigest(),
                           'scope_only_normalization': bool(globals_)})
direct = (root / 'DirectWitnesses.lean').read_text()
direct_body = '\n'.join(line for line in direct.splitlines()
                        if not line.startswith(('import ', '#print ')))
assembled = previous.splitlines()[0] + '\n\n' + '\n'.join(bodies) + '\n' + direct_body + '\n' + suffix
assert len(assembled.encode()) <= 524288
assert len(re.findall(r'\bsorry\b', assembled)) == 1
names = re.findall(r'^(?:theorem|lemma)\s+(\S+)', assembled, re.M)
assert len(names) == len(set(names)), 'duplicate theorem declaration'
backup = root / 'Target.before7841.lean'
if not backup.exists():
    backup.write_text(previous)
target.write_text(assembled)
record = {'scope': 'incomplete_target_integration', 'target_complete': False, 'official_checked': False,
          'target_sorry_count': 1, 'verified_balance_exclusions': [7873, 8513, 8761, 9433, 9473, 9833],
          'verified_direct_exclusions': [7561, 7817, 9497],
          'unverified_exclusion_candidate': 7841, 'remaining_cases': [7321],
          'direct_witnesses_sha256': hashlib.sha256(direct.encode()).hexdigest(),
          'bytes': len(assembled.encode()), 'sha256': hashlib.sha256(assembled.encode()).hexdigest(),
          'theorem_count': len(names), 'sources': source_records}
(root / 'target-integration.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(record, indent=2))

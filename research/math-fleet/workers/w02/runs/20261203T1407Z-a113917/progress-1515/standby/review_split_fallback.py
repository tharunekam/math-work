"""Verify the source change and all split-on-zero edges independently of the generator."""
from collections import deque
from hashlib import sha256
import json
from pathlib import Path

from check_orbit import digits_most_significant_first, maximal_blocks
from review_tree import main as review_original


def digest(raw):
    return sha256(raw).hexdigest()


root = Path(__file__).resolve().parents[1]
impl = root / 'implementation'
filename = 'oeis-a113917.R1.H2.R1.H1.lean'
original = (impl / filename).read_bytes()
modified = (impl / 'fallback' / filename).read_bytes()
fragment = (impl / 'SinglePassLogic.lean').read_bytes()
formal_root = (root.parent / 'a242802/resume-1314/scout-followup/113917-statement.lean').read_bytes()
official_import = b'import OMAReductions.R_oeis_a113917_R1_H2_R1\n'
inductive = b'private inductive LookupTree'
successor = b'private def successors'
rel = b'def ZeroSplit'
assert original.startswith(official_import) and modified.startswith(official_import)
assert modified.count(b'\nimport ') == original.count(b'\nimport ') == 0
assert original.split(inductive, 1)[1] == modified.split(inductive, 1)[1]
assert fragment.split(rel, 1)[1].split(successor, 1)[0].strip() == formal_root.split(rel, 1)[1].split(b'theorem main', 1)[0].strip()
new_logic = successor + modified.split(successor, 1)[1].split(inductive, 1)[0].strip(b'\n')
in_fragment = successor + fragment.split(successor, 1)[1].split(b'end TestOutput', 1)[0].strip(b'\n')
assert new_logic == in_fragment
assert b'((Nat.digits b (x ^ 2)).splitOn 0).map (Nat.ofDigits b)' in new_logic
assert (impl / 'SinglePassLogic.exit').read_text().strip() == '0'
log = (impl / 'SinglePassLogic.log').read_bytes()
assert b'SinglePassLogic.lean' in log and b'+ result=0' in log and b'+ exit 0' in log
original_audit = review_original(impl / filename)

# The reference set uses strict nonempty blocks. For the auxiliary function,
# independent integer place values implement Nat.ofDigits on split LSD-first lists.
seen, todo = {2}, deque([2])
while todo:
    n = todo.popleft()
    for y in maximal_blocks(6, n):
        if y not in seen:
            seen.add(y)
            todo.append(y)
table = seen | {0}
true_edges, auxiliary_edges, zero_edges, zero_occurrences = 0, 0, 0, 0
for x in table:
    least_first = digits_most_significant_first(x * x, 6)[::-1]
    targets = [sum(int(c) * 6**i for i, c in enumerate(piece)) for piece in least_first.split('0')]
    positive = maximal_blocks(6, x)
    assert [y for y in targets if y] == list(reversed(positive))
    assert set(targets) <= table
    if x == 0:
        assert targets == [0] and positive == []
    true_edges += len(set(positive))
    auxiliary_edges += len(set(targets))
    zero_edges += int(0 in targets)
    zero_occurrences += targets.count(0)
state_hash = digest(''.join(f'{n}\n' for n in sorted(seen)).encode())
assert state_hash == original_audit['positive_states_sha256']
assert len(table) == original_audit['nodes']
print(json.dumps({
    'candidate_sha256': digest(modified), 'candidate_bytes': len(modified),
    'baseline_sha256': digest(original), 'correspondence': 'canonical ZeroSplit relation verbatim in fragment; new successor and implication verbatim in candidate; entire tree/induction/checking suffix identical to separately audited baseline',
    'symbolic_file_sha256': digest(fragment), 'symbolic_log_sha256': digest(log), 'supplied_symbolic_compile_exit': 0,
    'tree_nodes': len(table), 'positive_states': len(seen), 'true_distinct_edges': true_edges,
    'auxiliary_distinct_edges': auxiliary_edges, 'sources_with_zero_target_including_zero': zero_edges,
    'auxiliary_zero_occurrences_including_source_zero': zero_occurrences, 'zero_to_zero_checked': True,
    'all_auxiliary_successors_in_table': True, 'all_true_edges_in_auxiliary_relation': True,
    'positive_states_sha256': state_hash, 'exact_target': 'OMA.R_oeis_a113917_R1_H2_R1.H1',
    'full_source_kernel_status': 'not compiled by this audit; separate standalone symbolic implication has an existing successful compiler receipt',
}, indent=2))

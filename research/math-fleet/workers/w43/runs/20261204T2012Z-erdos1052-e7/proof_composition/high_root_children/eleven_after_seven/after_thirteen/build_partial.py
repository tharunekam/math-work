"""Emit an ordinary Lean certificate for the three complete siblings of the 13 state."""
import hashlib
import json
from pathlib import Path

directory = Path(__file__).resolve().parent
base = [13, 11, 7, 5, 23, 137, 547]
states = {17: '.cut', 19: '.cut'}
definitions = []
interned = {}

def make_node(bound, window, children):
    key = (bound, window, tuple(children))
    if key not in interned:
        name = 'tree' + str(len(interned))
        branches = '[' + ', '.join(f'({prime}, {child})' for prime, child in children) + ']'
        definitions.append(f'def {name} : SharpCert := .node {bound} {window} {branches}')
        interned[key] = name
    return interned[key]

for prime in [29, 31, 43]:
    subdir = directory.parent / 'continuations' / f'5-7-11-13-{prime}'
    state = json.loads((subdir / 'checkpoint.json').read_text())
    assert state['status'] == 'COMPLETE_UNVERIFIED' and state['initial_X'] == [prime] + base
    rows = {}
    for segment in state['sealed_chunks']:
        path = subdir / 'chunks' / segment['file']
        assert hashlib.sha256(path.read_bytes()).hexdigest() == segment['sha256']
        for line in path.read_text().splitlines():
            row = json.loads(line)
            rows[row['id']] = row
    assert len(rows) == state['closed_nodes']
    def emit(node_id):
        node = rows[node_id]
        return make_node(node['U'], node['V'], [(p, emit(i)) for p, i in node['children']])
    states[prime] = emit(0)
model = json.loads((directory.parent / 'continuations/5-7-11-13-29/path.json').read_text())['path_checks'][-1]
assert model == {'X': base, 'N': 14, 'U': 44, 'V': 704, 'children': sorted(states)}
root = make_node(model['U'], model['V'], sorted(states.items()))
prefix = '''/-! Complete 29, 31 and 43 sibling certificates following 5, 7, 11 and 13.
The surviving 17 and 19 states are represented by explicit holes. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
namespace SevenHigh.ThirteenSiblings
open SevenHigh

'''
holes = f'[({[17]+base}, 18), ({[19]+base}, 20)]'
statement = f'theorem checked : SevenHighStrong.sharpCheck {holes} 64 {base} 14 {root} = true := by decide +kernel'
main = prefix + '\n'.join(definitions) + '\n\n' + statement + '\n'
ending = '\nend SevenHigh.ThirteenSiblings\n\n#print axioms SevenHigh.ThirteenSiblings.checked\n'
(directory / 'ThirteenSiblingsData.lean').write_text('import SevenHighStrongData\n\n' + main + ending)
proof = f'''
theorem residual {{m : Nat}} {{P : Finset Nat}} (C : Ctx P m) (s : St P {base} [3] 14) :
    St P {[17]+base} [3] 18 ∨ St P {[19]+base} [3] 20 := by
  by_contra missing
  refine SevenHighStrong.sharpSound C {holes} ?_ 64 {base} 14 {root} checked s
  intro X N h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h
  · rcases h with ⟨rfl, rfl⟩
    exact missing (Or.inl hs)
  · rcases h with ⟨rfl, rfl⟩
    exact missing (Or.inr hs)
'''
(directory / 'ThirteenSiblingsSound.lean').write_text('import SevenHighStrong\n\n' + main + proof + ending + '#print axioms SevenHigh.ThirteenSiblings.residual\n')
print(len(definitions), 'interned certificate nodes')

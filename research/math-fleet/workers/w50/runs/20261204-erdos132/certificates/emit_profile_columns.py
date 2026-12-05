"""Materialize all 24 exact feature columns of the common 4^6-profile domain."""
import argparse
from pathlib import Path


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('output', type=Path)
args = parser.parse_args()
namespace = 'Erdos132.Coverage.AllProfileColumns'
lines = [
    'module', 'public import ProfileTables', 'public section', f'namespace {namespace}',
    'open Erdos132.Coverage.ProfileMask', 'set_option maxRecDepth 32768',
    'set_option maxHeartbeats 0', 'set_option exponentiation.threshold 4096',
    '@[expose] def cols (f : Feature) : Nat := match f.site.val*4+f.shade.val with',
]
for i in range(6):
    for c in range(4):
        mask = sum(1 << x for x in range(4096) if (x >> (2*i)) & 3 == c)
        lines.append(f'  | {4*i+c} => {mask}')
lines.append('  | _ => 0')
for i in range(6):
    for c in range(4):
        lines.append(f'theorem bit{i}_{c} : cols ⟨{i},{c}⟩ = column id 4096 ⟨{i},{c}⟩ := by rfl')
lines.extend([
    'theorem correct : cols = column id 4096 := by',
    '  funext f', '  obtain ⟨⟨i,hi⟩,⟨c,hc⟩⟩ := f',
    '  have ii : ' + ' ∨ '.join(f'i = {i}' for i in range(6)) + ' := by omega',
    '  have cc : ' + ' ∨ '.join(f'c = {c}' for c in range(4)) + ' := by omega',
    '  rcases ii with ' + ' | '.join(['rfl'] * 6) + ' <;> rcases cc with ' + ' | '.join(['rfl'] * 4),
    '  all_goals first ' + ' '.join(f'| exact bit{i}_{c}' for i in range(6) for c in range(4)),
    f'end {namespace}', f'#print axioms {namespace}.correct',
])
args.output.write_text('\n'.join(lines) + '\n')

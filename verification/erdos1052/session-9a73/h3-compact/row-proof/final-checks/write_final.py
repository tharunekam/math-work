import hashlib
import json
from pathlib import Path
import re

workspace = Path('/workspace/scratch/8689b715cd6a')
repo = workspace / 'math-work'
binding = json.loads((workspace / 'row841-generator/input-binding.json').read_text())
data = json.loads((workspace / 'row841-generator/compact-paths.json').read_text())
points = data['checkpoints']
cell = binding['row']['certificate']
assert re.fullmatch(r'0x[0-9a-f]+', cell)
assert len(points) == 121 and points[0] == {'actions': 0, 'path': [], 'pending_count': 1}
assert points[-1] == {'actions': 3837, 'path': None, 'pending_count': 0}
assert [x['actions'] for x in points] == list(range(0, 3809, 32)) + [3837]
original = (workspace / 'frontier-agent/OriginalCellSixHoles10321.lean').read_text()
assert hashlib.sha256(original.encode()).hexdigest() == binding['header_sha256']
literal = re.search(r'theorem accepted : test \.sixHoles 10321 (0x[0-9a-f]+) = true', original).group(1)
assert cell == literal

imports = ['import lemmas.E1052Session9a73.Row841.Checkpoints']
imports += [f'import lemmas.E1052Session9a73.Row841.Segment{i:03d}' for i in range(120)]
source = '\n'.join(imports) + '''

/-!
# Complete original six-hole row 10321 from exact bounded segments

Session sess-20261214-0600-9a73 composes all 120 original-decoder transitions.
The total is 3837 actions, including the four zero opcodes after the 3833
explicitly encoded base-nine digits. The paths and numeric code are checked
at every segment; no unproved numerical premise enters this theorem.

Original mathematics, numeric verifier and certificate retain the authorship
recorded in PureNumericDefault and ced9's original CellSixHoles10321 source.
-/

namespace E1052Session9a73.Row841

open WitegForest WitegNumericInstructions WitegRejectedCover H3ResidualF2f3

/-- Symbolic endpoint transport keeps the exact frontier and both codes
explicit, without unfolding the original numerical run during assembly. -/
private theorem finish_frontier (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (root : Item)
    (start finish : Option Path) (initial startCode finishCode : Nat)
    (hs : start = some []) (hf : finish = none)
    (hc : startCode = initial) (hz : finishCode = 0)
    (h : frontierResidual P price c root start startCode =
      frontierResidual P price c root finish finishCode) :
    residual P price c [root] initial = some 0 := by
  subst start
  subst finish
  subst startCode
  subst finishCode
  exact (frontierResidual_initial P price c root initial).symm.trans
    (h.trans (frontierResidual_terminal P price c root 0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[32]? = some 10321 ∧
    sixHolesCells[32]? = some cell := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem configuration_valid : (makeConfig 10321 53 .sixHoles).valid = true := by
  decide +kernel

theorem base_positive : 0 < (10321 : Nat) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem cutoff_gt_four : 4 < cut := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem denominator_positive : 0 < (makeConfig 10321 53 .sixHoles).tailCap.den := by
  decide +kernel

theorem initial_code : codeAt 0 = initialCode := by
  simp only [codeAt, Nat.pow_zero, Nat.div_one]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem terminal_code : codeAt 3837 = 0 := by decide +kernel

/-- Every segment participates, ending only after all 3837 original actions. -/
theorem complete_frontier : R path000 (codeAt 0) = R path120 (codeAt 3837) := by
  calc
'''
for i in range(120):
    start = points[i]['actions']
    finish = points[i + 1]['actions']
    if i == 0:
        source += f'    R path{i:03d} (codeAt {start}) = R path{i+1:03d} (codeAt {finish}) := transition{i:03d}\n'
    else:
        source += f'    _ = R path{i+1:03d} (codeAt {finish}) := transition{i:03d}\n'
source += '''
/-- The chain returns the exact original residual computation with no work
and no certificate code remaining. -/
theorem residual_closed :
    residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 10321 53 .sixHoles).tailCap
        (WitegDyadicFast.fastTable 10321 53 cut))
      (makeConfig 10321 53 .sixHoles) [root] initialCode = some 0 :=
  finish_frontier WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (makeConfig 10321 53 .sixHoles).tailCap
      (WitegDyadicFast.fastTable 10321 53 cut))
    (makeConfig 10321 53 .sixHoles) root path000 path120 initialCode
    (codeAt 0) (codeAt 3837) rfl rfl initial_code terminal_code complete_frontier

/-- The unchanged original packed Boolean test, proved from exact segments. -/
theorem accepted : test .sixHoles 10321 cell = true := by
  have result := residual_closed
  unfold cut root initialCode at result
  exact test_of_residual .sixHoles 10321 cell configuration_valid base_positive
    cutoff_gt_four denominator_positive result

/-- The original search tree has no unresolved node. -/
theorem closed : (searchMode 10321 53 .sixHoles).unresolved = 0 :=
  single .sixHoles 10321 cell accepted

end E1052Session9a73.Row841
'''

final = repo / 'lemmas/E1052Session9a73/Row841/Final.lean'
final.parent.mkdir(parents=True, exist_ok=True)
final.write_text(source)

audit = '''import lemmas.E1052Session9a73.Row841.Final

/-! Exact original row contracts and recursive axiom audit.
Session sess-20261214-0600-9a73. No numerical proof is asserted by this audit
unless the full imported Final module and every segment have compiled. -/

namespace E1052Session9a73.Row841Audit

open WitegForest WitegNumericInstructions WitegRejectedCover

theorem exact_original_position : sixHoleRows[32]? = some 10321 ∧
    sixHolesCells[32]? = some CELL := by
  simpa only [E1052Session9a73.Row841.cell] using E1052Session9a73.Row841.position

theorem exact_original_test : test .sixHoles 10321 CELL = true := by
  simpa only [E1052Session9a73.Row841.cell] using E1052Session9a73.Row841.accepted

theorem exact_original_closure : (searchMode 10321 53 .sixHoles).unresolved = 0 :=
  @E1052Session9a73.Row841.closed

end E1052Session9a73.Row841Audit

'''.replace('CELL', cell)
names = ['position', 'configuration_valid', 'base_positive', 'cutoff_gt_four',
         'denominator_positive', 'initial_code', 'terminal_code',
         'complete_frontier', 'residual_closed', 'accepted', 'closed']
audit += '\n'.join('#print axioms E1052Session9a73.Row841.' + n for n in names) + '\n'
audit += '\n'.join('#print axioms E1052Session9a73.Row841Audit.' + n for n in
                   ['exact_original_position', 'exact_original_test', 'exact_original_closure']) + '\n'
audit_path = repo / 'verification/erdos1052/session-9a73/h3-compact/row-proof/FinalAudit.lean'
audit_path.parent.mkdir(parents=True, exist_ok=True)
audit_path.write_text(audit)
print(json.dumps({
    'status': 'source-only draft; segment compilation and final verification pending',
    'final_path': str(final.relative_to(repo)),
    'final_bytes': final.stat().st_size,
    'final_sha256': hashlib.sha256(final.read_bytes()).hexdigest(),
    'audit_path': str(audit_path.relative_to(repo)),
    'audit_bytes': audit_path.stat().st_size,
    'audit_sha256': hashlib.sha256(audit_path.read_bytes()).hexdigest(),
    'segments': 120,
    'actions': 3837,
    'admissions': 0,
}, indent=2))

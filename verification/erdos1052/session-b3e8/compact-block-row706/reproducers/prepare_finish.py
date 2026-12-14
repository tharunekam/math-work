#!/usr/bin/env python3
"""Compose the exact original row706 checks without repeating 27 transitions."""
from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parent
workspace = root.parent.parent
original = workspace/'h3-work/rows706-708-b3e8/actual/row706/proof/lemmas/E1052SessionB3e8/Row706/Final.lean'
source = original.read_text()
tail = source[source.index('theorem position :'):source.index('\nend E1052SessionB3e8.Row706')]
tail = tail.replace('theorem accepted : test ', 'theorem accepted : WitegNumericInstructions.test ')
code = '''import BlockChecksB3e8

/-! Composition of all exact original row706 segment checks.
Session sess-20261214-0606-b3e8. The inherited finite-search mathematics,
certificate and residual-adapter credits remain in the imported sources.
The original accepted and closed statements are retained literally. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052H3B3e8.BlockExperiment
open E1052SessionB3e8.Row706 H3ResidualF2f3 H3SegmentedF2f3
open WitegForest WitegNumericInstructions WitegRejectedCover

theorem claims_preserve_residual (first count : Nat) (h : Claims first count) :
    rowResidual (cursors.getD first ([], 0)) =
      rowResidual (cursors.getD (first + count) ([], 0)) := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih =>
    have step := checkSegment_preserves_residual WitegSingleExceptions.filter
      15569 53 .ordinary 70368744177664 (fuels.getD first 0)
      (cursors.getD first ([], 0)) (cursors.getD (first + 1) ([], 0)) h.1
    exact step.trans (by
      simpa only [Nat.add_assoc, Nat.add_comm 1 count] using ih (first + 1) h.2)

theorem residual_closed : rowResidual cursor00 = some 0 :=
  claims_preserve_residual 0 27 all_original_checks

''' + tail + '''

#print axioms claims_preserve_residual
#print axioms residual_closed
#print axioms position
#print axioms accepted
#print axioms closed
end E1052H3B3e8.BlockExperiment
'''
target = root/'project-02/BlockFinishB3e8.lean'
assert not target.exists(), 'Refuse to overwrite an earlier attempt'
target.write_text(code)
print(json.dumps({'new_source_bytes':len(code.encode()),'original_final_bytes':len(source.encode()),
    'original_final_sha256':hashlib.sha256(source.encode()).hexdigest(),
    'new_source_sha256':hashlib.sha256(code.encode()).hexdigest(),
    'status':'SOURCE_ONLY'},indent=2))

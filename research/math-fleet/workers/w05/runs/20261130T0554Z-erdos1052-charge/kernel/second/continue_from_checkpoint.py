"""Derive the full-root candidate from the immutable, checked 128-row fixture.

This transformation does not establish the full-root theorem. The output still
needs actual catalog imports, the unchanged official checker, and final review.
"""
from pathlib import Path
import argparse
import hashlib
import json

SOURCES = {
    '685e83c310087e7f09a5db2dd011eab245c9d00af3edb25bc9f26e2af9ffdda5':
        ('calibration128Check', 'replayChargeListForced 36 69247 2361183241434822606848 [43,61,79,127,13183,16381,69247] 390662 = some 397577'),
    'ff514c517332ce0bfdd2d688be5e345c9d63fa5ae431c051340f6094b0407498':
        ('calibration544Check', 'replayChargeListForced 40 3967 140737488355328 [43,67,103,127,157,3967] 724 = some 27659'),
}
H2_SHA256 = '680c94e596ac8a61de6e04b46a1d9b0d26321e552527439684d02b2fd4879438'
MODULE = 'R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1'
SOURCE_NAME = 'CalibrationHybridNat128FastForcedStrictTrialListAssembly.lean'

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--source', type=Path, default=Path(__file__).with_name(SOURCE_NAME))
p.add_argument('--output', type=Path, required=True)
args = p.parse_args()
raw = args.source.read_bytes()
source_hash = hashlib.sha256(raw).hexdigest()
assert source_hash in SOURCES
sample_name, sample_statement = SOURCES[source_hash]
text = raw.decode('utf-8')
h2 = 'def H2 : Prop :=' + text.split('def H2 : Prop :=', 1)[1].split('\nend OMA.', 1)[0]
assert hashlib.sha256(h2.encode()).hexdigest() == H2_SHA256
body = 'open Finset' + text.split('open Finset', 1)[1]
marker = 'set_option maxHeartbeats 100000000 in\n'
assert body.count(marker) == 1
body, footer = body.split(marker)
assert 'private theorem ' + sample_name in footer
assert sample_statement in footer
body = '\n'.join(line for line in body.splitlines() if not line.startswith('#print axioms '))
full = f'''import OMAReductions.{MODULE}

{body}

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 1000000 in
private theorem fullChargeCheck :
    replayChargeListForced 46 43 8388608 [5,13,17,31,43] 0 = some 978910 := by
  decide +kernel

end Erdos1052ChargeCertificate

theorem OMA.solution : OMA.{MODULE}.H2 :=
  Erdos1052ChargeCertificate.targetOfSupported
    (Erdos1052ChargeCertificate.replayChargeListForced_sound 46 43 8388608 [5,13,17,31,43] 0 978910
      Erdos1052ChargeCertificate.fullChargeCheck)
'''
args.output.write_text(full)
print(json.dumps({'file': str(args.output), 'bytes': len(full.encode()),
                  'sha256': hashlib.sha256(full.encode()).hexdigest(),
                  'full_root_kernel_checked': False}))

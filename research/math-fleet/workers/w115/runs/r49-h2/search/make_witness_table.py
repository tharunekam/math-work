"""Group proper divisors by candidate residue, independently of search-tree shape.

Every lookup result is an untrusted list of possible factors. The consumer must
test strict proper divisibility before excluding a candidate. The lists cover
all three published trees, including the small no-budget alternative.
"""
from collections import Counter
from pathlib import Path
import json

directory = Path(__file__).resolve().parent
witness = {}
for path in sorted(directory.glob('certificate_a*.json')):
    data = json.loads(path.read_text())
    witness.update(data['factors'])

buckets = [Counter() for _ in range(509)]
for candidate, divisor in witness.items():
    assert 1 < divisor < candidate and candidate % divisor == 0
    buckets[candidate % len(buckets)][divisor] += 1
rows = [[q for q, n in row.most_common()] for row in buckets]
for candidate, divisor in witness.items():
    assert divisor in rows[candidate % len(rows)]

# Keeping the top-level groups small permits normal kernel reduction for each
# selected array, including at the end of the complete proof file.
block_size = 32
blocks = [rows[s:s+block_size] for s in range(0,len(rows),block_size)]
text = ['namespace Phantom65537', '',
        '/-- Potential factors indexed by residue modulo 509. The caller checks divisibility. -/']
for index, block in enumerate(blocks):
    items = ',\n  '.join('['+', '.join(map(str,row))+']' for row in block)
    text += [f'private def divisorBlock{index} : Array (List Nat) := #[', '  '+items+']', '']
text += ['private def divisorBlocks : Array (Array (List Nat)) := #[', '  '+', '.join('divisorBlock'+str(i) for i in range(len(blocks)))+']', '',
         'def h2DivisorCandidates (candidate : Nat) : List Nat :=',
         '  let slot := candidate % 509',
         '  (divisorBlocks[slot / 32]!)[slot % 32]!', '',
         'end Phantom65537']
dest=directory/'WitnessTable.lean'
dest.write_text('\n'.join(text)+'\n')
print('constants',len(witness),'buckets',len(rows),'entries',sum(map(len,rows)),
      'longest',max(map(len,rows)),'bytes',dest.stat().st_size)

# Optional standalone verification for each concrete candidate in the union.
# The submission uses the table only, and applies its own gap checker.
import sys
if '--kernel-audit' in sys.argv:
    keys=sorted(witness)
    audit=['import WitnessTable','namespace Phantom65537','']
    for offset in range(0,len(keys),96):
        chunk=', '.join(map(str,keys[offset:offset+96]))
        audit += ['set_option maxRecDepth 4000 in', 'set_option maxHeartbeats 0 in',
                  f'example : ([{chunk}] : List Nat).all (fun y =>',
                  '    (h2DivisorCandidates y).any fun f => decide (1 < f ∧ f < y ∧ y % f = 0)) = true := by',
                  '  decide +kernel','']
    audit+=['end Phantom65537']
    (directory/'WitnessAudit.lean').write_text('\n'.join(audit)+'\n')

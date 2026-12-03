"""Produce short ordinary kernel proof batches; no Lean metaprograms or native code."""
from pathlib import Path
own=Path(__file__).resolve().parent.parent
out=['import ActivePartitions','import Mathlib.Tactic.IntervalCases','','namespace MO121687.FiniteGrid','']
def proof(g):
    return ['set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
            f'theorem active_{g} (j : ℕ) (hj : j<29) : activeChunk {g} j=true := by',
            '  interval_cases j <;> decide +kernel','']
for g in range(2,40):
    name=f'ActiveGroup{g:02}'
    (own/(name+'.lean')).write_text('\n'.join(out+proof(g)+[f'#print axioms active_{g}','end MO121687.FiniteGrid'])+'\n')
imports=['import ActiveGroup%02d'%g for g in range(2,40)]
glue=['','namespace MO121687.FiniteGrid','',
      'theorem active_coverage (g : ℕ) (hg : 2≤g) (hg\' : g<40) : ∀ j<29, activeChunk g j=true := by',
      '  interval_cases g']
glue +=['  · exact active_'+str(g) for g in range(2,40)]
(own/'ActiveCoverage.lean').write_text('\n'.join(imports+glue+['','#print axioms active_coverage','end MO121687.FiniteGrid'])+'\n')

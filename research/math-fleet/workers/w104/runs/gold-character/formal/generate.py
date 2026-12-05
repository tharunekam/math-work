from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from range import Field
here=Path(__file__).resolve().parent
source=here.parent/'wide'/'outputs.jsonl'
rows=[json.loads(x) for x in source.read_text().splitlines()]
selected=[r for r in rows if r['n']==14]
out=['import PackedWitness','','namespace MathFleet.W104.PackedWitness','open MathFleet.W23.A401119 OMA.S_oeis_a401119','set_option maxRecDepth 50000','set_option maxHeartbeats 10000000','']
for n in sorted({r['n'] for r in selected}):
    F=Field(n);red=F.mod^F.size
    out.extend([f'theorem model_{n} : packedPow {n} {red} 2 {n+1} (2^{n}) = 2 := by decide +kernel',''])
    for r in selected:
        if r['n']!=n: continue
        ps=r['inputs'];diffs=sorted({x^y for x in ps for y in ps if x!=y})
        table='['+','.join(f'({x},{F.pow(x,F.N-1)})' for x in diffs)+']'
        d=(1<<r['s'])+1+r['t']*(F.N//3);name=f"degree_{n}_gold_{r['s']}_cubic_{r['t']}"
        out += [f'private def {name}_inv (a : ℕ) : ℕ :=',
                f'  (({table} : List (ℕ × ℕ)).lookup a).getD 0',
                f'theorem {name} : 6 ≤ diffUnif {n} {d} := by',
                f'  have h := canonical_lower_bound {n} {red} {d.bit_length()} {d} {r["output"]} {ps} {name}_inv',
                f'    (by decide) (by decide) model_{n} (by decide +kernel)',
                f'  exact (show 6 ≤ ({ps} : List ℕ).toFinset.card by decide +kernel).trans h',
                f'#print axioms {name}','']
out += ['end MathFleet.W104.PackedWitness','']
(here/'FiniteGold.lean').write_text('\n'.join(out))

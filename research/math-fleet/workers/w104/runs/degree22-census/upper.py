"""Join small groups of field exclusions to packed arithmetic keys without a single large reduction."""
from pathlib import Path
import sys

out=Path(sys.argv[1])
out.mkdir(exist_ok=True,parents=True)
glue='''import Degree22Window
import Degree22ChartData
namespace MathFleet.W104.Degree22
open MathFleet.W104.Degree22Chart OMA.S_oeis_a401119
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def groupLength (g : ℕ) : ℕ := if g<165 then 64 else 1

def keysInRows (g : ℕ) (rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))) : Bool :=
  (List.range (groupLength g)).all (fun j => decide (readKey (64*g+j) ∈ rows.map Prod.fst))

def groupSound (g : ℕ) : Prop :=
  ∀ j, j<groupLength g → 6≤diffUnif 22 (readKey (64*g+j))

theorem sound_group (g : ℕ) (rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)))
    (checked : rows.all degree22LogRowCheck=true) (keys : keysInRows g rows=true) :
    groupSound g := by
  intro j hj
  have hm : readKey (64*g+j) ∈ rows.map Prod.fst :=
    of_decide_eq_true (List.all_eq_true.mp keys j (List.mem_range.mpr hj))
  obtain ⟨⟨v,b,ps⟩,hr,he⟩ := List.mem_map.mp hm
  change v=readKey (64*g+j) at he
  rw [← he]
  exact degree22_log_collision_six (List.all_eq_true.mp checked _ hr)

theorem cases166 {P : ℕ → Prop}
'''
glue+=''.join(f'    (h{i} : P {i})\n' for i in range(166))
glue+='    : ∀ i, i<166 → P i\n'+''.join(f'  | {i}, _ => h{i}\n' for i in range(166))
glue+='  | k+166, h => by omega\nend MathFleet.W104.Degree22\n'
(out/'Degree22IndexGlue.lean').write_text(glue)
for batch in range(8):
    body=f'import Degree22Batch{batch:02d}\nimport Degree22IndexGlue\nnamespace MathFleet.W104.Degree22\nset_option maxRecDepth 100000\nset_option maxHeartbeats 20000000\n'
    for i in range(21*batch,min(21*batch+21,166)):
        name=f'negative{i:03d}'
        body+=f'theorem {name}_keys : keysInRows {i} {name}=true := by decide +kernel\n'
        body+=f'theorem {name}_sound : groupSound {i} := sound_group _ _ {name}_checked {name}_keys\n'
    body+='end MathFleet.W104.Degree22\n'
    (out/f'Degree22IndexBatch{batch:02d}.lean').write_text(body)
body='\n'.join(f'import Degree22IndexBatch{i:02d}' for i in range(8))+'''
namespace MathFleet.W104.Degree22
open MathFleet.W104.Degree22Chart OMA.S_oeis_a401119
set_option maxRecDepth 100000

theorem every_group_sound : ∀ g, g<166 → groupSound g :=
  cases166 (P:=groupSound)
'''
body+=''.join('    '+' '.join(f'negative{i:03d}_sound' for i in range(k,min(k+6,166)))+'\n' for k in range(0,166,6))
body+='''
theorem readKey_sound (k : ℕ) (hk : k<10561) : 6≤diffUnif 22 (readKey k) := by
  have hg : k/64<166 := by omega
  have hj : k%64<groupLength (k/64) := by
    unfold groupLength
    split <;> omega
  have h := every_group_sound (k/64) hg (k%64) hj
  have he : 64*(k/64)+k%64=k := by omega
  simpa only [he] using h

theorem negativeKey_sound (i : ℕ) : 6≤diffUnif 22 (keyAt i) :=
  readKey_sound (i%10561) (Nat.mod_lt _ (by decide))

#print axioms negativeKey_sound
end MathFleet.W104.Degree22
'''
(out/'Degree22NegativeIndex.lean').write_text(body)

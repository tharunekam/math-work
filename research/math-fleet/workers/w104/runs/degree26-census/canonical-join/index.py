"""Join exact degree26 negative rows to chart keys, using W104's verified degree22 architecture.
No trust in generated rows: each group must have a checked original-field witness theorem.
"""
from pathlib import Path
import sys
out=Path(sys.argv[1])
out.mkdir(exist_ok=True,parents=True)

def cases(n):
    return (f"theorem cases{n} {{P : ℕ → Prop}}\n"+
        "".join(f"    (h{i} : P {i})\n" for i in range(n))+
        f"    : ∀ i, i<{n} → P i\n"+
        "".join(f"  | {i}, _ => h{i}\n" for i in range(n))+
        f"  | k+{n}, h => by omega\n")

def args(xs):
    return "".join("    "+" ".join(xs[k:k+6])+"\n" for k in range(0,len(xs),6))

ns="namespace MathFleet.W104.Degree26\n"
opts="set_option maxRecDepth 100000\nset_option maxHeartbeats 50000000\n"
end="end MathFleet.W104.Degree26\n"

glue='''import Degree26Window
import Degree26ChartData
namespace MathFleet.W104.Degree26
open MathFleet.W104.Degree26Chart OMA.S_oeis_a401119
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def groupLength (g : ℕ) : ℕ := if g<618 then 64 else 21
def batchLength (b : ℕ) : ℕ := if b<15 then 39 else 34

def keysInRows (g : ℕ) (rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))) : Bool :=
  (List.range (groupLength g)).all (fun j => decide (readKey (64*g+j) ∈ rows.map Prod.fst))

def groupSound (g : ℕ) : Prop :=
  ∀ j, j<groupLength g → 6≤diffUnif 26 (readKey (64*g+j))

theorem sound_group (g : ℕ) (rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)))
    (checked : rows.all degree26LogRowCheck=true) (keys : keysInRows g rows=true) :
    groupSound g := by
  intro j hj
  have hm : readKey (64*g+j) ∈ rows.map Prod.fst :=
    of_decide_eq_true (List.all_eq_true.mp keys j (List.mem_range.mpr hj))
  obtain ⟨⟨v,b,ps⟩,hr,he⟩ := List.mem_map.mp hm
  change v=readKey (64*g+j) at he
  rw [← he]
  exact degree26_log_collision_six (List.all_eq_true.mp checked _ hr)
'''
(out/'Degree26IndexGlue.lean').write_text(glue+"\n"+cases(39)+cases(34)+cases(16)+end)

for b in range(16):
    body=f'import Degree26Batch{b:02d}\nimport Degree26IndexGlue\n'+ns+opts
    length=39 if b<15 else 34
    for i in range(39*b,39*b+length):
        name=f'negative{i:03d}'
        body+=f'theorem {name}_keys : keysInRows {i} {name}=true := by decide +kernel\n'
        body+=f'theorem {name}_groupSound : groupSound {i} := sound_group _ _ {name}_checked {name}_keys\n'
    body+=f'theorem batch{b:02d}_sound : ∀ i, i<batchLength {b} → groupSound (39*{b}+i) :=\n'
    body+=f'  cases{length} (P := fun i => groupSound (39*{b}+i))\n'
    body+=args([f'negative{i:03d}_groupSound' for i in range(39*b,39*b+length)])
    (out/f'Degree26IndexBatch{b:02d}.lean').write_text(body+end)

body=''.join(f'import Degree26IndexBatch{i:02d}\n' for i in range(16))+ns+opts
body+='''open MathFleet.W104.Degree26Chart OMA.S_oeis_a401119

theorem all_batches_sound : ∀ b, b<16 → ∀ i, i<batchLength b → groupSound (39*b+i) :=
  cases16 (P := fun b => ∀ i, i<batchLength b → groupSound (39*b+i))
'''
body+=args([f'batch{b:02d}_sound' for b in range(16)])
body+='''
theorem every_group_sound (g : ℕ) (hg : g<619) : groupSound g := by
  have hb : g/39<16 := by omega
  have hi : g%39<batchLength (g/39) := by
    unfold batchLength
    split <;> omega
  have h := all_batches_sound (g/39) hb (g%39) hi
  have he : 39*(g/39)+g%39=g := by omega
  simpa only [he] using h

theorem readKey_sound (k : ℕ) (hk : k<39573) : 6≤diffUnif 26 (readKey k) := by
  have hg : k/64<619 := by omega
  have hj : k%64<groupLength (k/64) := by
    unfold groupLength
    split <;> omega
  have h := every_group_sound (k/64) hg (k%64) hj
  have he : 64*(k/64)+k%64=k := by omega
  simpa only [he] using h

theorem negativeKey_sound (i : ℕ) : 6≤diffUnif 26 (keyAt i) :=
  readKey_sound (i%39573) (Nat.mod_lt _ (by decide))

#print axioms negativeKey_sound
'''
(out/'Degree26NegativeIndex.lean').write_text(body+end)
print("Generated all 619 index groups across 16 batches, final block 21, final batch 34.")

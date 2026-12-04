"""Emit ordinary kernel decision goals for the pilot and the complete multiplier cover."""
from pathlib import Path
import json
from verify_bits import make_rules

here=Path(__file__).resolve().parent
(here/'lean').mkdir(exist_ok=True)
p=json.loads((here/'doubling-certificate.json').read_text())
ps=make_rules(p); W=p['wheel']; first=p['lower_exclusive']//W+1; last=p['upper_inclusive']//W
width=65536; count,rem=divmod(last-first+1,width)
lines=['public import WheelCover','','@[expose] public section','namespace W49.WheelCover','','def rules : List (ℕ × ℕ) := [']
items=[f'({q}, {pow(W,-1,q)})' for q in ps]
lines.extend('  '+', '.join(items[i:i+7])+(',' if i+7<len(items) else ']') for i in range(0,len(items),7))
lines+=['',f'def start : ℕ := {first}',f'def width : ℕ := {width}',
 '''/-- A finite arithmetic fact, measured separately from the semantic proof. -/
def BlockOK (j length : ℕ) : Prop :=
  unionMask (start + j*width) length rules % 2^length = 2^length - 1

instance (j length : ℕ) : Decidable (BlockOK j length) := by
  unfold BlockOK
  infer_instance

/-- Actual kernel reduction of the first 65,536 multiplier indices. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pilotMask : BlockOK 0 width := by decide +kernel

theorem block_excludes (j length : ℕ) (ok : BlockOK j length) :
    ∀ i < length, ¬ W49.FrontierWheelMath.Good (360360*(start + j*width + i)) := by
  exact covered rules (by dsimp [start, width]; omega) ok

/-- The first block immediately above Tölö's 10^13 bound, on the 360360 wheel. -/
theorem pilot_wheel_exclusion {n : ℕ} (large : 10000000000000 < n)
    (bound : n ≤ 360360*(27750028+65536)-1) (wheel : 360360 ∣ n) :
    ¬ W49.FrontierWheelMath.Good n := by
  obtain ⟨t, rfl⟩ := wheel
  have lo : 27750028 ≤ t := by omega
  have hi : t-27750028 < width := by dsimp [width]; omega
  have witness := block_excludes 0 width pilotMask (t-27750028) hi
  have same : start + 0*width + (t-27750028) = t := by dsimp [start, width]; omega
  rwa [same] at witness

#print axioms W49.WheelCover.pilotMask
#print axioms W49.WheelCover.pilot_wheel_exclusion
end W49.WheelCover
''']
(here/'lean/WheelCoverPilot.lean').write_text('module\n\n'+'\n'.join(lines))
full=['module','','public import WheelCoverPilot','','@[expose] public section','namespace W49.WheelCover','']
# Eight blocks per kernel goal. This keeps individual proof terms independently addressable.
chunk=8
for a in range(0,count,chunk):
    b=min(chunk,count-a)
    full+=['set_option maxHeartbeats 0 in','set_option maxRecDepth 100000 in',
           f'private theorem blocks_{a} (i : Fin {b}) : BlockOK ({a}+i.val) width :=',
           f'  (by decide +kernel : ∀ i : Fin {b}, BlockOK ({a}+i.val) width) i','']
full+=['set_option maxHeartbeats 0 in','set_option maxRecDepth 100000 in',f'private theorem last_block : BlockOK {count} {rem} := by decide +kernel','','set_option maxHeartbeats 0 in','set_option maxRecDepth 100000 in',
       f'private theorem full_blocks (j : ℕ) (hj : j < {count}) : BlockOK j width := by']
for a in range(0,count,chunk):
    b=min(chunk,count-a)
    full += [f'  by_cases h{a} : j < {a+b}',f'  · let i : Fin {b} := ⟨j-{a}, by omega⟩',
             f'    have eq : {a}+i.val = j := by dsimp [i]; omega', f'    simpa only [eq] using blocks_{a} i']
full+=['  omega','',f'''/-- Every wheel multiple in the full proposed doubling interval is excluded. -/
theorem doubling_wheel_exclusion {{n : ℕ}} (lo : 10000000000000 < n)
    (hi : n ≤ 20000000000000) (wheel : 360360 ∣ n) : ¬ W49.FrontierWheelMath.Good n := by
  obtain ⟨t, rfl⟩ := wheel
  let b := (t-start)/width
  let i := (t-start)%width
  have window : start ≤ t ∧ t ≤ {last} := by dsimp [start]; omega
  have decomp : start+b*width+i = t := by dsimp [start, width, b, i] at *; omega
  have fit : i < width := by dsimp [i, width]; omega
  by_cases early : b < {count}
  · have h := block_excludes b width (full_blocks b early) i fit
    rwa [decomp] at h
  · have only : b = {count} := by dsimp [b, width, start] at *; omega
    have small : i < {rem} := by dsimp [b, width, start, i] at *; omega
    have h := block_excludes {count} {rem} last_block i small
    rw [← only, decomp] at h
    exact h

#print axioms W49.WheelCover.doubling_wheel_exclusion
end W49.WheelCover
''']
(here/'lean/WheelCoverFull.lean').write_text('\n'.join(full))

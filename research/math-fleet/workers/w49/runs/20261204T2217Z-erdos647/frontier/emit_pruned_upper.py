"""Generate per-block upper-wheel decisions with once-proved prime validity."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATA = json.loads((ROOT/'upper-block-rules.json').read_text())
OUT = ROOT/'lean'
OUT.mkdir(exist_ok=True)
W, WIDTH = 360360, DATA['width']
FIRST, LAST = DATA['first_multiplier'], DATA['last_multiplier']
COUNT, TAIL = divmod(LAST-FIRST+1, WIDTH)
OPT = ['set_option maxHeartbeats 0 in', 'set_option maxRecDepth 100000 in']

def assemble(name, lines):
    (OUT/name).write_text('\n'.join(lines)+'\n')

pilot = ['module', '', 'public import WheelCoverFast', 'public import Mathlib.Tactic.NormNum.Prime', '',
         '@[expose] public section', 'namespace W49.WheelCover', '''
structure CheckedRow where
  rule : ℕ × ℕ
  ok : W49.WheelCoverFast.Valid rule

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rowTable : List CheckedRow := [''']
for idx,p in enumerate(DATA['rule_primes']):
    inv=pow(W,-1,p)
    pilot.append(f'  ⟨({p}, {inv}), ⟨by norm_num, by decide, by decide⟩⟩'+(',' if idx+1<len(DATA['rule_primes']) else ']'))
pilot += ['', 'def bitmaps : Array ℕ := #[']
values=DATA['selection_bitmaps']
for i in range(0,len(values),4):
    pilot.append('  '+', '.join(map(str,values[i:i+4]))+(',' if i+4<len(values) else ']'))
pilot += ['''
def selectRows : ℕ → List CheckedRow → List CheckedRow
  | _, [] => []
  | bits, r :: rs =>
      if bits % 2 = 1 then r :: selectRows (bits/2) rs else selectRows (bits/2) rs

def blockRules (j : ℕ) : List (ℕ × ℕ) :=
  (selectRows (bitmaps[j]?.getD 0) rowTable).map CheckedRow.rule

private theorem rules_valid (j : ℕ) :
    ∀ r ∈ blockRules j, W49.WheelCoverFast.Valid r := by
  intro r hr
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp hr
  exact row.ok

def start : ℕ := 27750028
def width : ℕ := 65536

def BlockOK (j length : ℕ) : Prop :=
  W49.WheelCoverFast.rawUnionMask (start+j*width) length (blockRules j) % 2^length = 2^length-1

instance (j length : ℕ) : Decidable (BlockOK j length) := by
  unfold BlockOK
  infer_instance

/-- A small arithmetic decision on the same pruned data and the same ungated mask. -/''', *OPT,
          'theorem smokeMask : BlockOK 0 256 := by decide +kernel','#print axioms W49.WheelCover.smokeMask','', *OPT,
          '''theorem pilotMask : BlockOK 0 width := by decide +kernel

theorem block_excludes (j length : ℕ) (ok : BlockOK j length) :
    ∀ i < length, ¬ W49.FrontierWheelMath.Good (360360*(start + j*width + i)) := by
  exact W49.WheelCoverFast.covered (blockRules j) (rules_valid j) (by dsimp [start, width]; omega) ok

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
end W49.WheelCover''']
assemble('WheelCoverPilot.lean',pilot)
full=['module','','public import WheelCoverPilot','','@[expose] public section','namespace W49.WheelCover','']
for j in range(1,COUNT):
    full += [*OPT,f'private theorem decision{j} : BlockOK {j} width := by decide +kernel','']
full += [*OPT,f'private theorem last_block : BlockOK {COUNT} {TAIL} := by decide +kernel','']
# Symbolic dispatch never unfolds a failing block test to compare distinct indices.
for first in range(0,COUNT,8):
    end=min(first+8,COUNT); js=range(first,end)
    full += [f'private theorem group{first} {{j : ℕ}} (lo : {first} ≤ j) (hi : j < {end}) : BlockOK j width := by',
             '  have options : '+' ∨ '.join(f'j = {n}' for n in js)+' := by omega',
             '  rcases options with '+' | '.join('rfl' for _ in js)]
    for n in js: full.append('  · exact '+(f'decision{n}' if n else 'pilotMask'))
    full.append('')
full += [*OPT, f'private theorem full_blocks (j : ℕ) (bound : j < {COUNT}) : BlockOK j width := by']
for first in range(0,COUNT,8):
    end=min(first+8,COUNT); full.extend([f'  by_cases below{first} : j < {end}',f'  · exact group{first} (by omega) below{first}'])
full.extend(['  omega','',f'''theorem doubling_wheel_exclusion {{n : ℕ}} (lo : 10000000000000 < n)
    (hi : n ≤ 20000000000000) (wheel : 360360 ∣ n) : ¬ W49.FrontierWheelMath.Good n := by
  obtain ⟨t, rfl⟩ := wheel
  let b := (t-start)/width
  let i := (t-start)%width
  have window : start ≤ t ∧ t ≤ {LAST} := by dsimp [start]; omega
  have decomp : start+b*width+i = t := by dsimp [start, width, b, i] at *; omega
  have fit : i < width := by dsimp [i, width]; omega
  by_cases early : b < {COUNT}
  · have h := block_excludes b width (full_blocks b early) i fit
    rwa [decomp] at h
  · have only : b = {COUNT} := by dsimp [b, width, start] at *; omega
    have small : i < {TAIL} := by dsimp [b, width, start, i] at *; omega
    have h := block_excludes {COUNT} {TAIL} last_block i small
    rw [← only, decomp] at h
    exact h

#print axioms W49.WheelCover.doubling_wheel_exclusion
end W49.WheelCover'''])
assemble('WheelCoverFull.lean',full)

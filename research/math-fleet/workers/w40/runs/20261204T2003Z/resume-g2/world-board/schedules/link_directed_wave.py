"""Generate the exact transfer over whole consecutive pages from the checked half-page equalities."""
import argparse
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('output',type=Path);p.add_argument('--pages',type=int,default=35)
a=p.parse_args();n=a.pages
assert 0<n<=35
s=f'import DirectedWaveRaw{n-1}\nimport DirectedChunks\nnamespace DirectedFirstWave{n}\nopen W40PackedBoard W40DirectedWorlds\n'
s+='''def mask : Nat := (1 <<< 17329)-1
def after : Nat → Board
  | 0 => W40SeedBenchmark.board
  | n+1 => applyRows W40Joint.read mask (directedBlock 0 n) (after n)
theorem preserves {v : Nat → Bool} {r : Nat} (rows : ∀ j, modelsClause v (W40Joint.read j))
    (initial : Good v r W40SeedBenchmark.board) (n : Nat) : Good v r (after n) := by
  induction n with
  | zero => exact initial
  | succ n ih => exact apply_good W40Joint.read rows mask _ (after n) ih
'''
for i in range(n):
    old='W40SeedBenchmark.board' if i==0 else f'DirectedWaveRaw{i-1}.result'
    curr=f'DirectedWaveRaw{i}'
    s+=f'''theorem transfer{i} : applyRows W40Joint.read mask (directedBlock 0 {i}) {old} = {curr}.result := by
  let xs := ((directedBlock 0 {i}).drop 0).take 128
  let ys := ((directedBlock 0 {i}).drop 128).take 128
  calc
    _ = applyRows W40Joint.read mask (xs++ys) {old} :=
      congrArg (fun rows => applyRows W40Joint.read mask rows {old}) (page_halves 0 {i}).symm
    _ = applyRows W40Joint.read mask ys (applyRows W40Joint.read mask xs {old}) := applyRows_append .. 
    _ = applyRows W40Joint.read mask ys {curr}.p0.val :=
      congrArg (fun b => applyRows W40Joint.read mask ys b) {curr}.p0.property
    _ = {curr}.result := {curr}.p1.property
theorem end{i} : after {i+1} = {curr}.result := by
  change applyRows W40Joint.read mask (directedBlock 0 {i}) (after {i}) = _
'''
    if i: s+=f'  rw [end{i-1}]\n'
    s+=f'  exact transfer{i}\n'
s+=f'''theorem result_good {{v : Nat → Bool}} {{r : Nat}} (rows : ∀ j, modelsClause v (W40Joint.read j))
    (initial : Good v r W40SeedBenchmark.board) : Good v r DirectedWaveRaw{n-1}.result := by
  rw [←end{n-1}]
  exact preserves rows initial _
end DirectedFirstWave{n}
#print axioms DirectedFirstWave{n}.end{n-1}
#print axioms DirectedFirstWave{n}.result_good
'''
a.output.write_text(s)

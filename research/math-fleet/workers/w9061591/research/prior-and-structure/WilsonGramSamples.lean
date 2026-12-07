import Mathlib

namespace W9061591.MaxwellSamples
open scoped BigOperators

abbrev Pair := {p : Fin 6 × Fin 6 // p.1 ≤ p.2}
abbrev Label := Option Pair

def active (r : Label) (i : Fin 6) : Bool :=
  match r with
  | none => false
  | some p => decide (i=p.val.1 ∨ i=p.val.2)

def tests (r c : Label) : ℤ :=
  match c with
  | none => 1
  | some p => if active r p.val.1 && active r p.val.2 then 1 else 0

private def diag (i : Fin 6) : Label := some ⟨(i,i),le_rfl⟩

def differences (r c : Label) : ℤ :=
  match r with
  | none => if c=none then 1 else 0
  | some p =>
    if c=r then 1
    else if p.val.1=p.val.2 then (if c=none then -1 else 0)
    else if c=diag p.val.1 ∨ c=diag p.val.2 then -1 else if c=none then 1 else 0

theorem label_card : Fintype.card Label = 22 := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem interpolation :
    (differences : Matrix Label Label ℤ) * (tests : Matrix Label Label ℤ) = 1 := by
  have point : ∀ i j, ((differences : Matrix Label Label ℤ) * tests) i j = (1 : Matrix Label Label ℤ) i j := by
    decide +kernel
  exact Matrix.ext fun i j => point i j

theorem zero_of_samples {w : Label → ℂ}
    (hw : ∀ r, ∑ i, (tests r i : ℂ)*w i = 0) : w=0 := by
  let f : Matrix Label Label ℤ →+* Matrix Label Label ℂ := (Int.castRingHom ℂ).mapMatrix
  have hm : f differences * f tests = 1 := by rw [← map_mul,interpolation,map_one]
  have hz : (f tests).mulVec w = 0 := funext hw
  calc
    w = (1 : Matrix Label Label ℂ).mulVec w := (Matrix.one_mulVec w).symm
    _ = (f differences * f tests).mulVec w := congrArg (fun M : Matrix Label Label ℂ => M.mulVec w) hm.symm
    _ = 0 := by rw [← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero]
end W9061591.MaxwellSamples

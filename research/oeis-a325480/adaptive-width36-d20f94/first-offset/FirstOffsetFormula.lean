import Lean.Elab.Tactic.Omega

namespace Owner36FirstOffset

-- This is the registered two-owner state after centering offsets at N-1.
def validFirst (N i j : Nat) : Bool :=
  let center : Int := ((N-1 : Nat) : Int)
  let x : Int := (j : Int) - center
  ([(3, (i : Int) - center), (2, (0 : Int))] : List (Nat × Int)).all
    (fun (_, y) => x != y && (x-y).natAbs < N)

private theorem abs_lt_iff (x : Int) (n : Nat) :
    x.natAbs < n ↔ -(n : Int) < x ∧ x < (n : Int) := by
  cases x <;> simp [Int.natAbs] <;> omega

/-- For a seed strictly left of the origin, the first owner step has two collisions
and one upper cutoff. This holds for every width, including 36. -/
theorem validFirst_iff {N i j : Nat} (hi : i < N-1) (hj : j < 2*N-1) :
    validFirst N i j = true ↔ j ≠ i ∧ j ≠ N-1 ∧ j < i+N := by
  simp [validFirst, abs_lt_iff]
  omega

theorem seed25 (j : Nat) (hj : j < 71) :
    validFirst 36 25 j = true ↔ j ≠ 25 ∧ j ≠ 35 ∧ j < 61 :=
  validFirst_iff (by decide) hj

#print axioms validFirst_iff
#print axioms seed25
end Owner36FirstOffset

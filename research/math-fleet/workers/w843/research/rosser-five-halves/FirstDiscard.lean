import Mathlib

namespace Fleet687.Rosser

variable {ι : Type*}

abbrev Gate := Nat → Nat → Bool

/-- Alternating inclusion-exclusion, stopping at the first selected prefix that
passes the gate with the prescribed parity. -/
def truncated (stop : Bool) (gate : Gate) (charge : ι → Nat) (v : ι → ℝ) :
    List ι → Bool → Nat → ℝ
  | [], _, _ => 1
  | p :: rest, parity, cost =>
      truncated stop gate charge v rest parity cost -
        v p * (if !parity == stop && gate (cost+charge p) (charge p) then 0
               else truncated stop gate charge v rest (!parity) (cost+charge p))

def remaining (v : ι → ℝ) : List ι → ℝ
  | [] => 1
  | p :: rest => (1-v p) * remaining v rest

/-- Each cut contributes its prefix weight times the exact unprocessed product. -/
def boundary (stop : Bool) (gate : Gate) (charge : ι → Nat) (v : ι → ℝ) :
    List ι → Bool → Nat → ℝ
  | [], _, _ => 0
  | p :: rest, parity, cost =>
      boundary stop gate charge v rest parity cost +
        v p * (if !parity == stop && gate (cost+charge p) (charge p) then remaining v rest
               else boundary stop gate charge v rest (!parity) (cost+charge p))

theorem truncated_add_boundary (stop : Bool) (gate : Gate) (charge : ι → Nat) (v : ι → ℝ)
    (ps : List ι) (parity : Bool) (cost : Nat) :
    truncated stop gate charge v ps parity cost +
      (if parity == stop then (1:ℝ) else -1) * boundary stop gate charge v ps parity cost =
      remaining v ps := by
  induction ps generalizing parity cost with
  | nil => simp [truncated, boundary, remaining]
  | cons p rest ih =>
    have skipBranch := ih parity cost
    have takeBranch := ih (!parity) (cost+charge p)
    cases stop <;> cases parity <;> cases branch : gate (cost+charge p) (charge p) <;>
      simp [truncated, boundary, remaining, branch] at skipBranch takeBranch ⊢ <;>
      nlinarith only [skipBranch, takeBranch, congrArg (v p * ·) takeBranch]

theorem remaining_nonneg (v : ι → ℝ) (h : ∀ p, v p≤1) (ps : List ι) :
    0 ≤ remaining v ps := by
  induction ps with
  | nil => simp [remaining]
  | cons p rest ih => exact mul_nonneg (sub_nonneg.mpr (h p)) ih

theorem boundary_nonneg (stop : Bool) (gate : Gate) (charge : ι → Nat) (v : ι → ℝ)
    (hv : ∀ p, 0 ≤ v p ∧ v p ≤ 1) (ps : List ι) (parity : Bool) (cost : Nat) :
    0 ≤ boundary stop gate charge v ps parity cost := by
  induction ps generalizing parity cost with
  | nil => simp [boundary]
  | cons p rest ih =>
    change 0 ≤ boundary stop gate charge v rest parity cost + v p * _
    apply add_nonneg (ih _ _) (mul_nonneg (hv p).1 ?_)
    split
    · exact remaining_nonneg v (fun q => (hv q).2) rest
    · exact ih _ _

theorem truncated_bounds (gate : Gate) (charge : ι → Nat) (v : ι → ℝ)
    (hv : ∀ p, 0≤v p ∧ v p≤1) (ps : List ι) :
    truncated false gate charge v ps false 0 ≤ remaining v ps ∧
    remaining v ps ≤ truncated true gate charge v ps false 0 := by
  have lower := truncated_add_boundary false gate charge v ps false 0
  have upper := truncated_add_boundary true gate charge v ps false 0
  have a := boundary_nonneg false gate charge v hv ps false 0
  have b := boundary_nonneg true gate charge v hv ps false 0
  simp at lower upper
  constructor <;> linarith

end Fleet687.Rosser

#print axioms Fleet687.Rosser.truncated_add_boundary
#print axioms Fleet687.Rosser.remaining_nonneg
#print axioms Fleet687.Rosser.boundary_nonneg
#print axioms Fleet687.Rosser.truncated_bounds

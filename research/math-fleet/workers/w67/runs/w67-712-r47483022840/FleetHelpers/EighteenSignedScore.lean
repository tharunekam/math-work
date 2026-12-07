prelude
import Init.Omega
import Init.Data.List.Basic

namespace FleetHelpers.EighteenSignedScore

/-- Signed maxima under successive vertex deletions. Each triple remains in n−3 deletions. -/
theorem signed_ceiling (f12 f13 f14 f15 f16 f17 f18 : Int)
    (base : f12 ≤ 124)
    (r13 : 10 * f13 ≤ 13 * f12) (r14 : 11 * f14 ≤ 14 * f13)
    (r15 : 12 * f15 ≤ 15 * f14) (r16 : 13 * f16 ≤ 16 * f15)
    (r17 : 14 * f17 ≤ 17 * f16) (r18 : 15 * f18 ≤ 18 * f17) :
    f13 ≤ 161 ∧ f14 ≤ 204 ∧ f15 ≤ 255 ∧ f16 ≤ 313 ∧ f17 ≤ 380 ∧ f18 ≤ 456 := by
  have h13 : f13 ≤ 161 := by omega
  have h14 : f14 ≤ 204 := by omega
  have h15 : f15 ≤ 255 := by omega
  have h16 : f16 ≤ 313 := by omega
  have h17 : f17 ≤ 380 := by omega
  exact ⟨h13,h14,h15,h16,h17,by omega⟩

def forkPairs : Nat → Nat
  | 0 => 0
  | d + 1 => forkPairs d + d

theorem forkTangent (d : Nat) : 6 * d ≤ forkPairs d + 21 := by
  induction d with
  | zero => decide
  | succ d ih =>
    change 6 * (d + 1) ≤ forkPairs d + d + 21
    by_cases h : 6 ≤ d
    · omega
    · have small : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
      rcases small with h | h | h | h | h | h <;> subst d <;> decide

def arcs : List Nat → Nat
  | [] => 0
  | d :: ds => d + arcs ds

def forks : List Nat → Nat
  | [] => 0
  | d :: ds => forkPairs d + forks ds

theorem sum_tangent (ds : List Nat) : 6 * arcs ds ≤ forks ds + 21 * ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have localBound := forkTangent d
    change 6 * (d + arcs ds) ≤ (forkPairs d + forks ds) + 21 * (ds.length + 1)
    omega

/-- Signed and fork counts give a global eighteen-point support inequality. -/
theorem support (ds : List Nat) (E H : Nat) (order : ds.length = 18)
    (partition : E + H + forks ds = 816) (signed : E ≤ H + 456) :
    E + 3 * arcs ds ≤ 825 := by
  have ht := sum_tangent ds
  omega

theorem excludes_484_114 (ds : List Nat) (H : Nat) (order : ds.length = 18)
    (arcCount : arcs ds = 114) (partition : 484 + H + forks ds = 816)
    (signed : 484 ≤ H + 456) : False := by
  have cap := support ds 484 H order partition signed
  omega

end FleetHelpers.EighteenSignedScore

#print axioms FleetHelpers.EighteenSignedScore.signed_ceiling
#print axioms FleetHelpers.EighteenSignedScore.excludes_484_114

import Init
namespace CayleyGrowth.HexagonProfiles

def close (a b : Nat) : Prop := a ≤ b+1 ∧ b ≤ a+1
instance (a b : Nat) : Decidable (close a b) := inferInstanceAs (Decidable (_ ∧ _))
def edge (a b : Nat) : Prop := a+1=b ∨ b+1=a
instance (a b : Nat) : Decidable (edge a b) := inferInstanceAs (Decidable (_ ∨ _))
def cycle (p : Nat → Nat → Prop) (a b c d e f : Nat) : Prop :=
  p a b ∧ p b c ∧ p c d ∧ p d e ∧ p e f ∧ p f a
instance (p : Nat → Nat → Prop) [DecidableRel p] (a b c d e f : Nat) :
    Decidable (cycle p a b c d e f) := inferInstanceAs (Decidable (_ ∧ _))

def frequencies (xs : List Nat) : List Nat := [xs.count 0, xs.count 1, xs.count 2, xs.count 3]
def possibleEven : List (List Nat) := [[1,2,2,1], [1,3,2,0], [2,3,1,0], [3,3,0,0]]

theorem radius_three (a b c d e f : Nat) (hc : cycle close a b c d e f) :
    c ≤ a+2 ∧ d ≤ a+3 ∧ e ≤ a+2 := by
  unfold cycle close at hc
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem four_even_shapes :
    ∀ a b c d e f : Fin 4, cycle edge a b c d e f →
      0 ∈ ([a,b,c,d,e,f] : List Nat) →
      frequencies [a,b,c,d,e,f] ∈ possibleEven := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem every_face_log_concave :
    ∀ a b c d e f : Fin 4, cycle close a b c d e f →
      let h : Nat → Nat := fun k => ([a,b,c,d,e,f] : List Nat).count k
      h 0*h 2 ≤ h 1*h 1 ∧ h 1*h 3 ≤ h 2*h 2 := by decide +kernel

set_option maxRecDepth 32768 in
theorem three_point_path_log_concave :
    ∀ a b c : Fin 3, close a b → close b c →
      let h : Nat → Nat := fun k => ([a,b,c] : List Nat).count k
      h 0*h 2 ≤ h 1*h 1 := by decide +kernel

end CayleyGrowth.HexagonProfiles
#print axioms CayleyGrowth.HexagonProfiles.radius_three
#print axioms CayleyGrowth.HexagonProfiles.four_even_shapes
#print axioms CayleyGrowth.HexagonProfiles.every_face_log_concave
#print axioms CayleyGrowth.HexagonProfiles.three_point_path_log_concave

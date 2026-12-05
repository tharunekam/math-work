import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace VegaFaceMass

abbrev Profile := Nat × Nat × Nat

def value (x y z : ℝ) (p : Profile) : ℝ :=
  (p.1 : ℝ) * x + (p.2.1 : ℝ) * y + (p.2.2 : ℝ) * z

def ceiling (x y z : ℝ) : ℝ := 5*x + 2*y + 2*z

private theorem mono (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    {p q : Profile} (h1 : p.1≤q.1) (h2 : p.2.1≤q.2.1) (h3 : p.2.2≤q.2.2) :
    value x y z p ≤ value x y z q := by
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) hx)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2) hy))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h3) hz)

private theorem full_value (x y z : ℝ) : value x y z (5,2,2) = ceiling x y z := by
  norm_num [value,ceiling]

private theorem loss_x (x y z : ℝ) : value x y z (4,2,2) = ceiling x y z - x := by
  norm_num [value,ceiling]
  ring

private theorem loss_y (x y z : ℝ) : value x y z (5,1,2) = ceiling x y z - y := by
  norm_num [value,ceiling]
  ring

private theorem loss_z (x y z : ℝ) : value x y z (5,2,1) = ceiling x y z - z := by
  norm_num [value,ceiling]
  ring

/-- An actual simultaneous maximizer certifies the affine formula on the closed face. -/
theorem ordinary {P : Set Profile} (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (bounds : ∀ p∈P, p.1≤5 ∧ p.2.1≤2 ∧ p.2.2≤2) (w : (5,2,2)∈P) :
    IsGreatest (value x y z '' P) (ceiling x y z) := by
  constructor
  · exact ⟨(5,2,2),w,full_value x y z⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨h1,h2,h3⟩ := bounds p hp
    exact (mono x y z hx hy hz (q:=(5,2,2)) h1 h2 h3).trans_eq (full_value x y z)

/-- When no independent mask saturates all coordinates, the loss equals the smallest
coefficient whenever the three single-coordinate deficits are individually attained. -/
theorem exceptional {P : Set Profile} (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (bounds : ∀ p∈P, p.1≤5 ∧ p.2.1≤2 ∧ p.2.2≤2)
    (missing : ∀ p∈P, p.1≤4 ∨ p.2.1≤1 ∨ p.2.2≤1)
    (w1 : (4,2,2)∈P) (w2 : (5,1,2)∈P) (w3 : (5,2,1)∈P) :
    IsGreatest (value x y z '' P) (ceiling x y z - min x (min y z)) := by
  constructor
  · rcases le_total x (min y z) with h | h
    · rw [min_eq_left h]
      exact ⟨(4,2,2),w1,loss_x x y z⟩
    · rw [min_eq_right h]
      rcases le_total y z with h' | h'
      · rw [min_eq_left h']
        exact ⟨(5,1,2),w2,loss_y x y z⟩
      · rw [min_eq_right h']
        exact ⟨(5,2,1),w3,loss_z x y z⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨h1,h2,h3⟩ := bounds p hp
    rcases missing p hp with e | e | e
    · calc
        _ ≤ value x y z (4,2,2) := mono x y z hx hy hz e h2 h3
        _ = ceiling x y z - x := loss_x x y z
        _ ≤ _ := sub_le_sub_left (min_le_left x (min y z)) _
    · calc
        _ ≤ value x y z (5,1,2) := mono x y z hx hy hz h1 e h3
        _ = ceiling x y z - y := loss_y x y z
        _ ≤ _ := sub_le_sub_left ((min_le_right x (min y z)).trans (min_le_left y z)) _
    · calc
        _ ≤ value x y z (5,2,1) := mono x y z hx hy hz h1 h2 e
        _ = ceiling x y z - z := loss_z x y z
        _ ≤ _ := sub_le_sub_left ((min_le_right x (min y z)).trans (min_le_right y z)) _

end VegaFaceMass
#print axioms VegaFaceMass.ordinary
#print axioms VegaFaceMass.exceptional

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FleetHelpers.CyclicWeightEquality

def forward (a b c : ℝ) : ℝ :=
  3 * (a^2*b + b^2*c + c^2*a) + 6*a*b*c

def reverse (a b c : ℝ) : ℝ :=
  3 * (b^2*a + c^2*b + a^2*c) + 6*a*b*c

def gap (u v z p q : ℝ) : ℝ :=
  5*u^3 + p*u^2*v + q*u*v^2 + 13*v^3 + z*(18*u^2 + 18*u*v + 18*v^2)

theorem gap_eq_zero {u v z p q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hp : 0 ≤ p) (hq : 0 ≤ q) : gap u v z p q = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have eu : u = 0 := by
      by_contra hn
      have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hn)
      have hg : 0 < gap u v z p q := by unfold gap; positivity
      exact (ne_of_gt hg) h
    have ev : v = 0 := by
      by_contra hn
      have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm hn)
      have hg : 0 < gap u v z p q := by unfold gap; positivity
      exact (ne_of_gt hg) h
    exact ⟨eu,ev⟩
  · rintro ⟨rfl,rfl⟩
    simp [gap]

theorem forward_gap (a b c : ℝ) :
    5*(a+b+c)^3 - 9*forward a b c = gap (a-b) (b-c) c 3 6 := by
  unfold forward gap
  ring

theorem reverse_gap (a b c : ℝ) :
    5*(a+b+c)^3 - 9*reverse a b c = gap (a-b) (b-c) c 30 33 := by
  unfold reverse gap
  ring

theorem forward_eq {a b c : ℝ} (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c) :
    9*forward a b c = 5*(a+b+c)^3 ↔ a=b ∧ b=c := by
  calc
    9*forward a b c = 5*(a+b+c)^3 ↔ 5*(a+b+c)^3 - 9*forward a b c = 0 := by
      constructor <;> intro h <;> linarith
    _ ↔ a-b = 0 ∧ b-c = 0 := by
      rw [forward_gap]
      exact gap_eq_zero (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc) hc (by positivity) (by positivity)
    _ ↔ a=b ∧ b=c := by simp only [sub_eq_zero]

theorem reverse_eq {a b c : ℝ} (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c) :
    9*reverse a b c = 5*(a+b+c)^3 ↔ a=b ∧ b=c := by
  calc
    9*reverse a b c = 5*(a+b+c)^3 ↔ 5*(a+b+c)^3 - 9*reverse a b c = 0 := by
      constructor <;> intro h <;> linarith
    _ ↔ a-b = 0 ∧ b-c = 0 := by
      rw [reverse_gap]
      exact gap_eq_zero (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc) hc (by positivity) (by positivity)
    _ ↔ a=b ∧ b=c := by simp only [sub_eq_zero]

end FleetHelpers.CyclicWeightEquality

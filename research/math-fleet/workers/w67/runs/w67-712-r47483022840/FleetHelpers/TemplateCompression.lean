import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Compression on a two-colour face of a homogeneous tensor cubic. -/
noncomputable section
namespace FleetHelpers.TemplateCompression
open scoped BigOperators
def faceValue (c l m A B D u v x y : ℝ) : ℝ :=
  c + l*x + m*y + 3*A*x^2 + 6*B*x*y + 3*D*y^2 + 3*u*x^2*y + 3*v*x*y^2

theorem chord (c l m A B D u v x y : ℝ) :
    x*faceValue c l m A B D u v (x+y) 0 + y*faceValue c l m A B D u v 0 (x+y) -
      (x+y)*faceValue c l m A B D u v x y =
    3*x*y*(x+y)*(A+D-2*B-u*x-v*y) := by
  unfold faceValue
  ring

theorem endpoint_of_chord {x y p a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : (x+y)*p ≤ x*a+y*b) : p ≤ a ∨ p ≤ b := by
  by_cases ha : p ≤ a
  · exact Or.inl ha
  right
  by_contra hb
  have h₁ := mul_lt_mul_of_pos_left (lt_of_not_ge ha) hx
  have h₂ := mul_lt_mul_of_pos_left (lt_of_not_ge hb) hy
  rw [add_mul] at h
  exact (not_lt_of_ge h) (add_lt_add h₁ h₂)

theorem face_endpoint (c l m A B D u v x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (h : 0 ≤ A+D-2*B-u*x-v*y) :
    faceValue c l m A B D u v x y ≤ faceValue c l m A B D u v (x+y) 0 ∨
    faceValue c l m A B D u v x y ≤ faceValue c l m A B D u v 0 (x+y) := by
  apply endpoint_of_chord hx hy
  apply sub_nonneg.mp
  rw [chord]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx.le) hy.le)
    (add_nonneg hx.le hy.le)) h

theorem compatible_columns {I : Type*} (s : Finset I) (a b d z : I → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ z i) (h : ∀ i ∈ s, 2*b i ≤ a i + d i) :
    2*(∑ i ∈ s, b i*z i) ≤ (∑ i ∈ s, a i*z i)+(∑ i ∈ s, d i*z i) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hh := mul_le_mul_of_nonneg_right (h i hi) (hn i hi)
  simpa only [add_mul, mul_assoc] using hh

/-- Masses obtained by moving all mass of b onto a, for two distinct colours. -/
def merge {I : Type*} [DecidableEq I] (w : I → ℝ) (a b i : I) : ℝ :=
  if i = b then 0 else if i = a then w a+w b else w i

def support {I : Type*} [Fintype I] (w : I → ℝ) : Finset I :=
  Finset.univ.filter fun i => 0 < w i

theorem merge_nonneg {I : Type*} [DecidableEq I] (w : I → ℝ) (hn : ∀ i, 0 ≤ w i)
    (a b i : I) : 0 ≤ merge w a b i := by
  by_cases hb : i = b
  · simp [merge, hb]
  by_cases ha : i = a
  · simpa only [merge, if_neg hb, if_pos ha] using add_nonneg (hn a) (hn b)
  simpa [merge, ha, hb] using hn i

theorem merge_mass {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ)
    {a b : I} (hab : a ≠ b) : (∑ i, merge w a b i) = ∑ i, w i := by
  classical
  have he (i : I) : merge w a b i = w i +
      (if i = a then w b else 0) - (if i = b then w b else 0) := by
    by_cases hb : i = b
    · subst i
      simp [merge, Ne.symm hab]
    by_cases ha : i = a
    · simp [merge, hb, ha]
    simp [merge, hb, ha]
  simp [he, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem merge_support_lt {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ)
    {a b : I} (ha : a ∈ support w) (hb : b ∈ support w) :
    (support (merge w a b)).card < (support w).card := by
  classical
  have hs : support (merge w a b) ⊆ (support w).erase b := by
    intro i hi
    have hp : 0 < merge w a b i := (Finset.mem_filter.mp hi).2
    have hn : i ≠ b := by
      intro eq
      simp [merge, eq] at hp
    refine Finset.mem_erase.mpr ⟨hn, ?_⟩
    by_cases eq : i = a
    · exact eq.symm ▸ ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [merge, hn, eq] using hp⟩
  exact lt_of_le_of_lt (Finset.card_le_card hs) (Finset.card_erase_lt_of_mem hb)

/-- Any objective admitting one of the two endpoint moves on every incompatible
positive pair attains at least its starting value on a clique-supported profile. -/
theorem compress_to_clique {I : Type*} [Fintype I] [DecidableEq I]
    (P : (I → ℝ) → ℝ) (R : I → I → Prop)
    (step : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → ∀ a ∈ support w, ∀ b ∈ support w,
      a ≠ b → ¬R a b → P w ≤ P (merge w a b) ∨ P w ≤ P (merge w b a))
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = (∑ i, x i) ∧ P x ≤ P w ∧
      ∀ a ∈ support w, ∀ b ∈ support w, a ≠ b → R a b := by
  classical
  let S (k : ℕ) := ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧
    (∑ i, w i) = (∑ i, x i) ∧ P x ≤ P w ∧ (support w).card = k
  have hn : ∃ k, S k := ⟨_, x, hx, rfl, le_rfl, rfl⟩
  obtain ⟨w, hw, hm, hp, hk⟩ := Nat.find_spec hn
  refine ⟨w, hw, hm, hp, ?_⟩
  intro a ha b hb hab
  by_contra no
  have exclude (i j : I) (hi : i ∈ support w) (hj : j ∈ support w) (hij : i ≠ j)
      (hP : P w ≤ P (merge w i j)) : False := by
    have found : S (support (merge w i j)).card :=
      ⟨_, merge_nonneg w hw i j, (merge_mass w hij).trans hm, hp.trans hP, rfl⟩
    have lt := merge_support_lt w hi hj
    rw [hk] at lt
    exact (Nat.not_lt_of_ge (Nat.find_min' hn found)) lt
  rcases step w hw a ha b hb hab no with l | r
  · exact exclude a b ha hb hab l
  · exact exclude b a hb ha hab.symm r

end FleetHelpers.TemplateCompression

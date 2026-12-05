import Mathlib

/-!
# Odd coefficient layers on a signed simplicial boundary

A codimension-one face of a closed facet pseudomanifold has two incident facets.
Their independently oriented incidence coefficients are units. Removing one
signed unit from every odd top coefficient gives an exact decomposition of the
integer ℓ¹ boundary norm, including when the two incidence orientations agree.
-/

namespace W112.BoundaryPeeling

/-- The oriented unit layer, extended by zero at coefficient zero. -/
def signLayer (x : ℤ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

/-- The remaining coefficient after removing the oriented unit and dividing by two. -/
def remainderLayer (x : ℤ) : ℤ := (x - signLayer x) / 2

theorem odd_decomposition (x : ℤ) (hx : Odd x) :
    x = signLayer x + 2 * remainderLayer x := by
  obtain ⟨k, hk⟩ := hx
  unfold remainderLayer signLayer
  split_ifs <;> omega

private theorem shape (x : ℤ) (hx : Odd x) :
    (signLayer x = 1 ∧ 0 ≤ remainderLayer x) ∨
      (signLayer x = -1 ∧ remainderLayer x ≤ 0) := by
  obtain ⟨k, hk⟩ := hx
  unfold remainderLayer signLayer
  split_ifs <;> omega

/-- Absolute boundary contributions from the unit and remaining layers add exactly. -/
theorem scalar_peeling (x y : ℤ) (hx : Odd x) (hy : Odd y) :
    |x + y| = |signLayer x + signLayer y| +
      2 * |remainderLayer x + remainderLayer y| := by
  have dx := odd_decomposition x hx
  have dy := odd_decomposition y hy
  rcases shape x hx with ⟨sx, rx⟩ | ⟨sx, rx⟩ <;>
    rcases shape y hy with ⟨sy, ry⟩ | ⟨sy, ry⟩ <;>
    simp only [abs_eq_max_neg, max_def] <;> split_ifs <;> omega

private theorem unit_odd (s x : ℤ) (hs : s = 1 ∨ s = -1) (hx : Odd x) :
    Odd (s * x) := by
  obtain ⟨k, hk⟩ := hx
  rcases hs with rfl | rfl
  · exact ⟨k, by simpa using hk⟩
  · exact ⟨-k - 1, by simp only [neg_one_mul]; omega⟩

private theorem unit_layers (s x : ℤ) (hs : s = 1 ∨ s = -1) (hx : Odd x) :
    signLayer (s * x) = s * signLayer x ∧
      remainderLayer (s * x) = s * remainderLayer x := by
  have d := odd_decomposition x hx
  have ds := odd_decomposition (s * x) (unit_odd s x hs hx)
  rcases hs with rfl | rfl
  · simp
  · simp only [neg_one_mul] at ds ⊢
    have h : signLayer (-x) = -signLayer x := by
      unfold signLayer
      split_ifs <;> omega
    exact ⟨h, by omega⟩

/-- Direct row identity for the two literal ±1 coefficients in a signed boundary. -/
theorem oriented_row_peeling (s t x y : ℤ) (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) (hx : Odd x) (hy : Odd y) :
    |s * x + t * y| = |s * signLayer x + t * signLayer y| +
      2 * |s * remainderLayer x + t * remainderLayer y| := by
  have a := unit_layers s x hs hx
  have b := unit_layers t y ht hy
  simpa only [a.1, a.2, b.1, b.2] using
    scalar_peeling (s * x) (t * y) (unit_odd s x hs hx) (unit_odd t y ht hy)

/-- The two facets and actual incidence signs at a codimension-one target face. -/
structure OrientedRidge (Facet : Type*) where
  left : Facet
  right : Facet
  leftCoeff : ℤ
  rightCoeff : ℤ
  left_unit : leftCoeff = 1 ∨ leftCoeff = -1
  right_unit : rightCoeff = 1 ∨ rightCoeff = -1

variable {Facet Ridge : Type*}

/-- Total absolute boundary coefficient on a specified finite set of physical ridges. -/
def variation (rows : Finset Ridge) (inc : Ridge → OrientedRidge Facet)
    (z : Facet → ℤ) : ℤ :=
  ∑ e ∈ rows, |(inc e).leftCoeff * z (inc e).left + (inc e).rightCoeff * z (inc e).right|

theorem variation_peeling (rows : Finset Ridge) (inc : Ridge → OrientedRidge Facet)
    (z : Facet → ℤ) (hz : ∀ f, Odd (z f)) :
    variation rows inc z = variation rows inc (fun f => signLayer (z f)) +
      2 * variation rows inc (fun f => remainderLayer (z f)) := by
  simp only [variation, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  exact oriented_row_peeling _ _ _ _ (inc e).left_unit (inc e).right_unit (hz _) (hz _)

theorem variation_sign_le (rows : Finset Ridge) (inc : Ridge → OrientedRidge Facet)
    (z : Facet → ℤ) (hz : ∀ f, Odd (z f)) :
    variation rows inc (fun f => signLayer (z f)) ≤ variation rows inc z := by
  have hn : 0 ≤ variation rows inc (fun f => remainderLayer (z f)) :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h := variation_peeling rows inc z hz
  omega

/-- A lower bound for every orientation is retained in addition to the full remainder cost. -/
theorem variation_lower_bound (rows : Finset Ridge) (inc : Ridge → OrientedRidge Facet)
    (z : Facet → ℤ) (hz : ∀ f, Odd (z f)) (s : ℤ)
    (bound : ∀ u : Facet → ℤ, (∀ f, u f = 1 ∨ u f = -1) → 2 * s ≤ variation rows inc u) :
    2 * s + 2 * variation rows inc (fun f => remainderLayer (z f)) ≤ variation rows inc z := by
  have h := bound (fun f => signLayer (z f)) (fun f =>
    (shape (z f) (hz f)).elim (fun q => Or.inl q.1) (fun q => Or.inr q.1))
  rw [variation_peeling rows inc z hz]
  exact add_le_add_right h _

private theorem scalar_defect_le (x y m : ℤ) (hx : Odd x) (hy : Odd y)
    (mx : m ≤ |x|) (my : m ≤ |y|) :
    m * |signLayer x + signLayer y| ≤ |x + y| := by
  have dx := odd_decomposition x hx
  have dy := odd_decomposition y hy
  rcases shape x hx with ⟨sx, rx⟩ | ⟨sx, rx⟩ <;>
    rcases shape y hy with ⟨sy, ry⟩ | ⟨sy, ry⟩
  all_goals simp only [sx, sy]
  all_goals norm_num
  all_goals simp only [abs_eq_max_neg, max_def] at mx my ⊢
  all_goals split_ifs at * <;> omega

/-- A frustrated incidence costs at least the minimum amplitude on its two facets. -/
theorem oriented_row_defect_le (s t x y m : ℤ) (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) (hx : Odd x) (hy : Odd y)
    (mx : m ≤ |x|) (my : m ≤ |y|) :
    m * |s * signLayer x + t * signLayer y| ≤ |s * x + t * y| := by
  have mx' : m ≤ |s * x| := by
    rcases hs with h | h <;> simpa [h] using mx
  have my' : m ≤ |t * y| := by
    rcases ht with h | h <;> simpa [h] using my
  simpa only [(unit_layers s x hs hx).1, (unit_layers t y ht hy).1] using
    scalar_defect_le (s * x) (t * y) m (unit_odd s x hs hx) (unit_odd t y ht hy) mx' my'

/-- Uniform minimum physical amplitude times the orientation variation bounds the total. -/
theorem variation_defect_le (rows : Finset Ridge) (inc : Ridge → OrientedRidge Facet)
    (z : Facet → ℤ) (hz : ∀ f, Odd (z f)) (m : ℤ) (hm : ∀ f, m ≤ |z f|) :
    m * variation rows inc (fun f => signLayer (z f)) ≤ variation rows inc z := by
  simp only [variation, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  exact oriented_row_defect_le _ _ _ _ _ (inc e).left_unit (inc e).right_unit
    (hz _) (hz _) (hm _) (hm _)

/-- Below three times the orientation variation some literal facet has coefficient ±1. -/
theorem exists_unit_of_variation_lt (rows : Finset Ridge) (inc : Ridge → OrientedRidge Facet)
    (z : Facet → ℤ) (hz : ∀ f, Odd (z f))
    (small : variation rows inc z < 3 * variation rows inc (fun f => signLayer (z f))) :
    ∃ f, z f = 1 ∨ z f = -1 := by
  by_contra h
  have amplitude (f : Facet) : 3 ≤ |z f| := by
    have hn : ¬(z f = 1 ∨ z f = -1) := fun hf => h ⟨f, hf⟩
    obtain ⟨k, hk⟩ := hz f
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> omega
  exact (not_le_of_gt small) (variation_defect_le rows inc z hz 3 amplitude)

end W112.BoundaryPeeling

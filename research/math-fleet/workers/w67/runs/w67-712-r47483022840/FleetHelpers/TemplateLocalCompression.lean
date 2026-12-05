import FleetHelpers.TemplateTensor

/-! An obstruction to merging two masses only matters if the witnessing
colour has positive mass. Minimal support exposes an irreducible induced
subtemplate, an improvement on using the obstruction graph of all colours. -/
noncomputable section
namespace FleetHelpers.TemplateTensor
open scoped BigOperators
open FleetHelpers.TemplateCompression

def pairCoefficient {I : Type*} [DecidableEq I] (E : List (Word I)) (a b k : I) : ℝ :=
  quad E (unit k) (direction a b) +
    (unit k b-unit k a)*value E (direction a b)

theorem local_endpoint {I : Type*} [Fintype I] [DecidableEq I] (E : List (Word I))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {a b : I} (hab : a ≠ b)
    (ha : 0 < w a) (hb : 0 < w b)
    (good : ∀ k ∈ support w, 0 ≤ pairCoefficient E a b k) :
    value E w ≤ value E (merge w a b) ∨ value E w ≤ value E (merge w b a) := by
  classical
  let d := direction a b
  have hn : 0 ≤ ∑ k, w k*pairCoefficient E a b k := by
    apply Finset.sum_nonneg
    intro k _
    rcases (hw k).eq_or_lt with eq | hk
    · simp [← eq]
    exact mul_nonneg (hw k) (good k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))
  change 0 ≤ ∑ k, w k*(quad E (unit k) d + (unit k b-unit k a)*value E d) at hn
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul] at hn
  simp only [mul_sub, Finset.sum_sub_distrib] at hn
  have coef : 0 ≤ quad E w d+(w b-w a)*value E d := by
    simpa [← basis_sum, unit, mul_ite] using hn
  have hh := directional_chord E w d (w a) (w b)
  obtain ⟨e₁,e₂⟩ := endpoint_vectors w hab
  change (fun k => w k+w b*d k) = _ at e₁
  change (fun k => w k-w a*d k) = _ at e₂
  rw [e₁,e₂] at hh
  apply endpoint_of_chord ha hb
  apply sub_nonneg.mp
  rw [hh]
  exact mul_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) (add_nonneg ha.le hb.le)) coef

/-- A template attaining any proposed excess has an induced subtemplate
attaining it in which each pair has an actual, currently positive obstruction. -/
theorem irreducible_support {I : Type*} [Fintype I] [DecidableEq I] (E : List (Word I))
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = (∑ i, x i) ∧ value E x ≤ value E w ∧
      ∀ a ∈ support w, ∀ b ∈ support w, a ≠ b →
        ∃ k ∈ support w, pairCoefficient E a b k < 0 := by
  classical
  let S (n : ℕ) := ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧
    (∑ i, w i) = (∑ i, x i) ∧ value E x ≤ value E w ∧ (support w).card = n
  have ex : ∃ n, S n := ⟨_, x, hx, rfl, le_rfl, rfl⟩
  obtain ⟨w,hn,hm,hv,hk⟩ := Nat.find_spec ex
  refine ⟨w,hn,hm,hv,?_⟩
  intro a ha b hb hab
  by_contra absent
  have good (k : I) (hk : k ∈ support w) : 0 ≤ pairCoefficient E a b k := by
    apply le_of_not_gt
    exact fun h => absent ⟨k,hk,h⟩
  have exclude (i j : I) (hi : i ∈ support w) (hj : j ∈ support w) (hij : i ≠ j)
      (hP : value E w ≤ value E (merge w i j)) : False := by
    have found : S (support (merge w i j)).card :=
      ⟨_, merge_nonneg w hn i j, (merge_mass w hij).trans hm, hv.trans hP, rfl⟩
    have lt := merge_support_lt w hi hj
    rw [hk] at lt
    exact (Nat.not_lt_of_ge (Nat.find_min' ex found)) lt
  rcases local_endpoint E w hn hab (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 good with l | r
  · exact exclude a b ha hb hab l
  · exact exclude b a hb ha hab.symm r

end FleetHelpers.TemplateTensor

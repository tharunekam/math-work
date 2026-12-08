import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Data.Sign.Defs
import Mathlib.Topology.Order.IntermediateValue

/-! # Finite samples for signs of real univariate polynomials

Take the product of the nonzero input polynomials. Every sign vector occurs
at one of its roots, a root of its derivative, or one of two explicit tail
points. The sample set is formed after specializing any parameters. -/

namespace W863UnivariateSamples

open Polynomial Set
open scoped BigOperators Polynomial

variable {ι : Type*}

noncomputable def realRoots (p : ℝ[X]) : Finset ℝ := p.roots.toFinset

noncomputable def radius (s : Finset ℝ) : ℝ := (∑ z ∈ s, |z|) + 1

theorem inside_radius (s : Finset ℝ) {z : ℝ} (hz : z ∈ s) :
    -radius s < z ∧ z < radius s := by
  have h : |z| ≤ ∑ t ∈ s, |t| := Finset.single_le_sum (fun t _ => abs_nonneg t) hz
  exact abs_lt.mp (h.trans_lt (lt_add_one _))

noncomputable def samples (p : ℝ[X]) : Finset ℝ := by
  classical
  exact realRoots p ∪ (realRoots p.derivative ∪ {-radius (realRoots p), radius (realRoots p)})

private theorem between_roots (p : ℝ[X]) (hp : p ≠ 0) {a b : ℝ}
    (ha : a ∈ realRoots p) (hb : b ∈ realRoots p) (ab : a < b) :
    ∃ y ∈ realRoots p.derivative, a < y ∧ y < b := by
  have hA := (Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp ha)
  have hB := (Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hb)
  have hd : p.derivative ≠ 0 := by
    intro zero
    have c : p = C (p.coeff 0) := eq_C_of_derivative_eq_zero zero
    have atA : p.eval a = 0 := hA
    rw [c, eval_C] at atA
    exact hp (c.trans (by rw [atA, map_zero]))
  obtain ⟨y, hy, der⟩ := exists_deriv_eq_zero ab p.continuousOn (hA.trans hB.symm)
  refine ⟨y, ?_, hy⟩
  change y ∈ p.derivative.roots.toFinset
  rwa [Multiset.mem_toFinset, mem_roots hd, IsRoot, ← p.deriv]

/-- Move a point to a sample without crossing a root, or keep it as a root. -/
theorem sample_interval (p : ℝ[X]) (hp : p ≠ 0) (x : ℝ) :
    ∃ y ∈ samples p, x = y ∨ ∀ t ∈ uIcc x y, t ∉ realRoots p := by
  classical
  let s := realRoots p
  by_cases hx : x ∈ s
  · exact ⟨x, Finset.mem_union_left _ hx, Or.inl rfl⟩
  let lo := s.filter fun t => t < x
  let hi := s.filter fun t => x < t
  by_cases hlo : lo.Nonempty
  · by_cases hhi : hi.Nonempty
    · let a := lo.max' hlo
      let b := hi.min' hhi
      have ha : a ∈ s ∧ a < x := Finset.mem_filter.mp (Finset.max'_mem lo hlo)
      have hb : b ∈ s ∧ x < b := Finset.mem_filter.mp (Finset.min'_mem hi hhi)
      have clear (t : ℝ) (at_ : a < t) (tb : t < b) : t ∉ s := by
        intro ht
        rcases lt_trichotomy t x with h | h | h
        · exact (not_lt_of_ge (Finset.le_max' lo t (Finset.mem_filter.mpr ⟨ht,h⟩))) at_
        · exact hx (h ▸ ht)
        · exact (not_lt_of_ge (Finset.min'_le hi t (Finset.mem_filter.mpr ⟨ht,h⟩))) tb
      obtain ⟨y, hy, ay, yb⟩ := between_roots p hp ha.1 hb.1 (ha.2.trans hb.2)
      refine ⟨y, Finset.mem_union_right _ (Finset.mem_union_left _ hy), Or.inr ?_⟩
      intro t ht
      exact clear t ((lt_min ha.2 ay).trans_le ht.1) (ht.2.trans_lt (max_lt hb.2 yb))
    · refine ⟨radius s, Finset.mem_union_right _ (Finset.mem_union_right _ (by
        change radius s ∈ ({-radius s, radius s} : Finset ℝ)
        simp)), Or.inr ?_⟩
      intro t ht root
      have tx : t < x := lt_of_le_of_ne
        (le_of_not_gt (fun h => hhi ⟨t, Finset.mem_filter.mpr ⟨root,h⟩⟩))
        (fun eqn => hx (eqn ▸ root))
      exact (not_lt_of_ge ht.1) (lt_min tx (inside_radius s root).2)
  · refine ⟨-radius s, Finset.mem_union_right _ (Finset.mem_union_right _ (by
      change -radius s ∈ ({-radius s, radius s} : Finset ℝ)
      simp)), Or.inr ?_⟩
    intro t ht root
    have xt : x < t := lt_of_le_of_ne
      (le_of_not_gt (fun h => hlo ⟨t, Finset.mem_filter.mpr ⟨root,h⟩⟩))
      (fun eqn => hx (eqn.symm ▸ root))
    exact (not_lt_of_ge ht.2) (max_lt xt (inside_radius s root).1)

noncomputable def activeProduct [Fintype ι] (P : ι → ℝ[X]) : ℝ[X] := by
  classical
  exact (Finset.univ.filter fun i => P i ≠ 0).prod P

theorem activeProduct_ne_zero [Fintype ι] (P : ι → ℝ[X]) : activeProduct P ≠ 0 := by
  classical
  unfold activeProduct
  exact Finset.prod_ne_zero_iff.mpr fun _ hi => (Finset.mem_filter.mp hi).2

private theorem root_of_factor [Fintype ι] (P : ι → ℝ[X]) (i : ι) (hi : P i ≠ 0)
    {z : ℝ} (hz : (P i).eval z = 0) : z ∈ realRoots (activeProduct P) := by
  classical
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots (activeProduct_ne_zero P)).mpr
  change (activeProduct P).eval z = 0
  rw [activeProduct, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩) hz

private theorem sign_on_interval (p : ℝ[X]) (a b : ℝ)
    (clear : ∀ t ∈ uIcc a b, p.eval t ≠ 0) :
    SignType.sign (p.eval a) = SignType.sign (p.eval b) := by
  have no : 0 ∉ uIcc (p.eval a) (p.eval b) := by
    intro h
    obtain ⟨t, ht, eqn⟩ := intermediate_value_uIcc p.continuousOn h
    exact clear t ht eqn
  rcases lt_or_gt_of_ne (clear a left_mem_uIcc) with ha | ha <;>
    rcases lt_or_gt_of_ne (clear b right_mem_uIcc) with hb | hb
  · rw [sign_neg ha, sign_neg hb]
  · exact (no (mem_uIcc_of_le ha.le hb.le)).elim
  · exact (no (mem_uIcc_of_ge hb.le ha.le)).elim
  · rw [sign_pos ha, sign_pos hb]

noncomputable def signs (P : ι → ℝ[X]) (x : ℝ) : ι → SignType :=
  fun i => SignType.sign ((P i).eval x)

/-- No sign changes on an interval avoiding the whole active root set. -/
theorem signs_eq_on_interval [Fintype ι] (P : ι → ℝ[X]) (x y : ℝ)
    (clear : ∀ t ∈ uIcc x y, t ∉ realRoots (activeProduct P)) : signs P x = signs P y := by
  funext i
  by_cases zero : P i = 0
  · simp only [signs, zero, eval_zero]
  · exact sign_on_interval (P i) x y fun t ht root =>
      clear t ht (root_of_factor P i zero root)

/-- Every realized sign vector has a representative in a finite sample set. -/
theorem representative [Fintype ι] (P : ι → ℝ[X]) (x : ℝ) :
    ∃ y ∈ samples (activeProduct P), signs P x = signs P y := by
  obtain ⟨y, hy, eqn | clear⟩ := sample_interval (activeProduct P) (activeProduct_ne_zero P) x
  · exact ⟨y, hy, eqn ▸ rfl⟩
  · exact ⟨y, hy, signs_eq_on_interval P x y clear⟩

/-- One quantified scalar can be tested on this finite set for any Boolean
combination of polynomial sign conditions. -/
theorem exists_iff_samples [Fintype ι] (P : ι → ℝ[X]) (accept : (ι → SignType) → Prop) :
    (∃ x : ℝ, accept (signs P x)) ↔ ∃ y ∈ samples (activeProduct P), accept (signs P y) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, same⟩ := representative P x
    exact ⟨y, hy, same ▸ hx⟩
  · rintro ⟨y, _, hy⟩
    exact ⟨y, hy⟩

end W863UnivariateSamples

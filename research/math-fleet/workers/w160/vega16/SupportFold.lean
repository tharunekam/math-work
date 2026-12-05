import DefectTransfer

namespace W160DefectTransfer

open W160CoreCircle W160VegaRounding

private def tripleSet (i : C) : Finset C := {i,i+1,i+2}

set_option maxRecDepth 10000 in
private theorem triple_independent : ∀ i : C, ∀ x ∈ tripleSet i,
    ∀ y ∈ tripleSet i, ¬ coreRel x y := by decide +kernel

private theorem triple_mass (f : C → ℝ) (i : C) :
    (∑ j, (if j ∈ tripleSet i then (1:ℝ) else 0)*f j) = tripleMass f i := by
  have distinct : ∀ k : C, k ≠ k+1 ∧ k ≠ k+2 ∧ k+1 ≠ k+2 := by decide +kernel
  obtain ⟨h01,h02,h12⟩ := distinct i
  have eqset : Finset.univ.filter (fun j : C => j ∈ tripleSet i) = tripleSet i := by
    ext j
    simp
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, eqset]
  simp [tripleSet, tripleMass, h01, h02, h12] <;> ring

/-- Support homomorphisms use the original independent-set hypothesis directly.
No conditions on positive capacities within an individual fiber are required. -/
theorem sparse_mask_of_support_fold (φ : V → C) (w : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hn : (∑ z, w z) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) →
      (∑ x ∈ I, w x) < 2/5)
    (hgood : ∀ x y : V, adj x y → 0 < w x → 0 < w y → coreRel (φ x) (φ y)) :
    ∃ (K : Finset V) (k : V), k ∉ K ∧
      (∑ x ∈ K, w x) ≤ 1/2 ∧ 1/2 - (∑ x ∈ K, w x) ≤ w k ∧
      25 * energy (choose w K k) ≤ 1 := by
  classical
  apply projected_sparse_mask φ w hw hn 0 le_rfl
  · intro i
    let I := Finset.univ.filter (fun x => 0 < w x ∧ φ x ∈ tripleSet i)
    have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ adj x y := by
      intro x hx y hy he
      obtain ⟨hxp,hxf⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨hyp,hyf⟩ := (Finset.mem_filter.mp hy).2
      exact triple_independent i _ hxf _ hyf (hgood x y he hxp hyp)
    have hm : (∑ x ∈ I, w x) = tripleMass (push φ w) i := by
      change (∑ x ∈ Finset.univ.filter _, w x) = _
      rw [Finset.sum_filter, ← triple_mass, ← weighted_push]
      apply Finset.sum_congr rfl
      intro x _
      by_cases ha : 0 < w x
      · by_cases hb : φ x ∈ tripleSet i <;> simp [ha,hb]
      · have hz : w x=0 := le_antisymm (le_of_not_gt ha) (hw x)
        simp [hz]
    have hsmall := hind I hI
    rw [hm] at hsmall
    unfold bary
    linarith only [hsmall]
  · have hterm (x y : V) :
        (if adj x y ∧ ¬coreRel (φ x) (φ y) then w x*w y else 0) = 0 := by
      split
      next h =>
        by_cases ha : 0 < w x
        · by_cases hb : 0 < w y
          · exact (h.2 (hgood x y h.1 ha hb)).elim
          · rw [le_antisymm (le_of_not_gt hb) (hw y),mul_zero]
        · rw [le_antisymm (le_of_not_gt ha) (hw x),zero_mul]
      next => rfl
    simp only [hterm,Finset.sum_const_zero]
    norm_num

theorem sparse_mask_of_zero_fold_defect (reverse : Bool) (w : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hn : (∑ z, w z) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) →
      (∑ x ∈ I, w x) < 2/5)
    (hdef : defects reverse w = 0) :
    ∃ (K : Finset V) (k : V), k ∉ K ∧
      (∑ x ∈ K, w x) ≤ 1/2 ∧ 1/2 - (∑ x ∈ K, w x) ≤ w k ∧
      25 * energy (choose w K k) ≤ 1 := by
  apply sparse_mask_of_support_fold (fold reverse) w hw hn hind
  intro x y hxy hx hy
  by_contra hbad
  let term (a b : V) : ℝ :=
    if adj a b ∧ ¬coreRel (fold reverse a) (fold reverse b) then w a*w b else 0
  have hnon (a b : V) : 0 ≤ term a b := by
    dsimp only [term]; split <;> first | exact mul_nonneg (hw _) (hw _) | rfl
  have hinner : term x y ≤ ∑ b, term x b :=
    Finset.single_le_sum (fun b _ => hnon x b) (Finset.mem_univ y)
  have houter : (∑ b, term x b) ≤ ∑ a, ∑ b, term a b :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hnon a b)) (Finset.mem_univ x)
  have hsum := hinner.trans houter
  change term x y ≤ ∑ a, ∑ b, if adj a b ∧ ¬coreRel (fold reverse a) (fold reverse b)
    then w a*w b else 0 at hsum
  rw [four_defects,hdef] at hsum
  have hpos : 0 < term x y := by simpa [term,hxy,hbad] using mul_pos hx hy
  exact (not_lt_of_ge hsum) hpos

end W160DefectTransfer

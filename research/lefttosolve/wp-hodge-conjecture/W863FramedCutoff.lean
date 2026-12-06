import W863FrameAction
import W863ProductDeformation

/-! The positive-cutoff condition in an arbitrary pair of invertible frames. -/

namespace W863FramedCutoff

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863FlagData
open W863FrameAction W863ProductDeformation W863ProductCutoff

variable {n m : ℕ}

/-- A product point lies in the admissible frame locus exactly when some pair
of nonzero transformed coordinates has index sum at most the degree. -/
theorem transformed_good_iff (k : ℕ) (A : Frames n m) (hA : A ∈ openFrames n m)
    (x : Board n m) (z : Coordinates n) (w : Coordinates m)
    (hz : z ≠ 0) (hw : w ≠ 0) (ez : projPt z = x.1.val) (ew : projPt w = x.2.val) :
    productAction A hA x ∈ good n m k ↔
      ∃ i : Fin (n+1), ∃ j : Fin (m+1), i.val + j.val ≤ k ∧ A.1.mulVec z i ≠ 0 ∧ A.2.mulVec w j ≠ 0 := by
  rw [mem_good_iff k (productAction A hA x) (A.1.mulVec z) (A.2.mulVec w)
    (frameAction_repr A.1 hA.1 x.1 z hz ez).symm (frameAction_repr A.2 hA.2 x.2 w hw ew).symm]
  constructor
  · rintro ⟨p, ⟨i, hi, hni⟩, j, hj, hnj⟩
    exact ⟨i, j, (Nat.add_le_add hi hj).trans p.property, hni, hnj⟩
  · rintro ⟨i, j, h, hi, hj⟩
    exact ⟨⟨(i,j), h⟩, ⟨i, le_rfl, hi⟩, j, le_rfl, hj⟩

/-- In terms of the first nonzero coordinates the condition is one natural-number inequality. -/
theorem transformed_good_first (k : ℕ) (A : Frames n m) (hA : A ∈ openFrames n m)
    (x : Board n m) (z : Coordinates n) (w : Coordinates m)
    (hz : z ≠ 0) (hw : w ≠ 0) (ez : projPt z = x.1.val) (ew : projPt w = x.2.val)
    (p : Fin (n+1)) (q : Fin (m+1)) (hp : A.1.mulVec z p ≠ 0) (hq : A.2.mulVec w q ≠ 0)
    (fp : ∀ i, i < p → A.1.mulVec z i = 0) (fq : ∀ j, j < q → A.2.mulVec w j = 0) :
    productAction A hA x ∈ good n m k ↔ p.val + q.val ≤ k := by
  rw [transformed_good_iff k A hA x z w hz hw ez ew]
  constructor
  · rintro ⟨i, j, h, hi, hj⟩
    have le₁ : p ≤ i := le_of_not_gt (fun hl => hi (fp i hl))
    have le₂ : q ≤ j := le_of_not_gt (fun hl => hj (fq j hl))
    exact (Nat.add_le_add (show p.val ≤ i.val from le₁) (show q.val ≤ j.val from le₂)).trans h
  · intro h
    exact ⟨p, q, h, hp, hq⟩

end W863FramedCutoff

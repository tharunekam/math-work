import W34SignedPacking
import W34PackingFamily

/-!
# Proper four-positive, two-negative blocks
-/

open scoped BigOperators

namespace W34FourTwoFamily

open W34Signed
open W34PackingFamily (Block)

def blocks (A : Finset ℕ) (t : ℤ) : Finset Block :=
  ((Finset.powersetCard 4 A) ×ˢ (Finset.powersetCard 2 A)).filter (fun B =>
    Disjoint B.1 B.2 ∧ ((B.1.sum id : ℕ) : ℤ) - ((B.2.sum id : ℕ) : ℤ) = t)

theorem mem_blocks {A : Finset ℕ} {t : ℤ} {B : Block} :
    B ∈ blocks A t ↔ B.1 ⊆ A ∧ B.2 ⊆ A ∧ B.1.card = 4 ∧ B.2.card = 2 ∧
      Disjoint B.1 B.2 ∧ ((B.1.sum id : ℕ) : ℤ) - ((B.2.sum id : ℕ) : ℤ) = t := by
  simp only [blocks, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
  tauto

theorem blocks_mono {A B : Finset ℕ} (h : B ⊆ A) (t : ℤ) : blocks B t ⊆ blocks A t := by
  intro C hC
  rcases mem_blocks.mp hC with ⟨hp, hq, hrest⟩
  exact mem_blocks.mpr ⟨hp.trans h, hq.trans h, hrest⟩

theorem block_six_le {A : Finset ℕ} {t : ℤ} {B : Block} (hB : B ∈ blocks A t) :
    6 ≤ A.card := by
  obtain ⟨hp, hq, hc, hd, hdisj, _⟩ := mem_blocks.mp hB
  have hcard := Finset.card_le_card (Finset.union_subset hp hq)
  rw [Finset.card_union_of_disjoint hdisj, hc, hd] at hcard
  exact hcard

theorem erase_block_loss {A : Finset ℕ} (i : ℕ) (t : ℤ) :
    ((blocks A t).filter (fun B => i ∈ B.1 ∪ B.2)).card =
      (blocks A t).card - (blocks (A.erase i) t).card := by
  have heq : (blocks A t).filter (fun B => i ∈ B.1 ∪ B.2) =
      blocks A t \ blocks (A.erase i) t := by
    ext B
    constructor
    · intro h
      rcases Finset.mem_filter.mp h with ⟨hB, hi⟩
      apply Finset.mem_sdiff.mpr
      refine ⟨hB, ?_⟩
      intro hb
      obtain ⟨hp, hq, _⟩ := mem_blocks.mp hb
      have hi' := Finset.union_subset hp hq hi
      exact (Finset.mem_erase.mp hi').1 rfl
    · intro h
      rcases Finset.mem_sdiff.mp h with ⟨hB, hno⟩
      apply Finset.mem_filter.mpr
      refine ⟨hB, ?_⟩
      by_contra hbad
      apply hno
      obtain ⟨hp, hq, hrest⟩ := mem_blocks.mp hB
      apply mem_blocks.mpr
      refine ⟨?_, ?_, hrest⟩
      · intro j hj
        refine Finset.mem_erase.mpr ⟨?_, hp hj⟩
        rintro rfl
        exact hbad (Finset.mem_union_left _ hj)
      · intro j hj
        refine Finset.mem_erase.mpr ⟨?_, hq hj⟩
        rintro rfl
        exact hbad (Finset.mem_union_right _ hj)
  rw [heq, Finset.card_sdiff_of_subset (blocks_mono (Finset.erase_subset _ _) t)]

theorem eq_parts_of_shared_three
    {A P Q P' Q' I J : Finset ℕ} (hB3 : IsB3 A)
    (hPA : P ⊆ A) (hQA : Q ⊆ A)
    (hP'A : P' ⊆ A) (hQ'A : Q' ⊆ A)
    (hPQ : Disjoint P Q)
    (hcP : P.card = 4) (hcQ : Q.card = 2)
    (hcP' : P'.card = 4) (hcQ' : Q'.card = 2)
    (hIP : I ⊆ P) (hIP' : I ⊆ P')
    (hJQ : J ⊆ Q) (hJQ' : J ⊆ Q')
    (hcIJ : I.card + J.card = 3)
    (hsum : P.sum id + Q'.sum id =
      P'.sum id + Q.sum id) :
    P = P' ∧ Q = Q' := by
  have hcPI := Finset.card_sdiff_add_card_eq_card hIP
  have hcP'I := Finset.card_sdiff_add_card_eq_card hIP'
  have hcQJ := Finset.card_sdiff_add_card_eq_card hJQ
  have hcQ'J := Finset.card_sdiff_add_card_eq_card hJQ'
  have hsPI := Finset.sum_sdiff (f := id) hIP
  have hsP'I := Finset.sum_sdiff (f := id) hIP'
  have hsQJ := Finset.sum_sdiff (f := id) hJQ
  have hsQ'J := Finset.sum_sdiff (f := id) hJQ'
  change (P \ I).sum id + I.sum id = P.sum id at hsPI
  change (P' \ I).sum id + I.sum id = P'.sum id at hsP'I
  change (Q \ J).sum id + J.sum id = Q.sum id at hsQJ
  change (Q' \ J).sum id + J.sum id = Q'.sum id at hsQ'J
  have hresidual :
      (P \ I).sum id + (Q' \ J).sum id =
        (P' \ I).sum id + (Q \ J).sum id := by
    omega
  have hdisj : Disjoint (P \ I) (Q \ J) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.disjoint_left.mp hPQ)
      (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
  obtain ⟨hPdiff, hQdiff⟩ :=
    W34SignedPacking.disjoint_parts_eq_of_cross_sum (U := P \ I) (V := Q \ J)
      (U' := P' \ I) (V' := Q' \ J) hB3
      (fun x hx => hPA (Finset.mem_sdiff.mp hx).1)
      (fun x hx => hQA (Finset.mem_sdiff.mp hx).1)
      (fun x hx => hP'A (Finset.mem_sdiff.mp hx).1)
      (fun x hx => hQ'A (Finset.mem_sdiff.mp hx).1)
      hdisj (by omega) (by omega) (by omega) hresidual
  have hPsub : P ⊆ P' := by
    intro x hx
    by_cases hxI : x ∈ I
    · exact hIP' hxI
    · have hxDiff : x ∈ P \ I := Finset.mem_sdiff.mpr ⟨hx, hxI⟩
      rw [hPdiff] at hxDiff
      exact (Finset.mem_sdiff.mp hxDiff).1
  have hQsub : Q ⊆ Q' := by
    intro x hx
    by_cases hxJ : x ∈ J
    · exact hJQ' hxJ
    · have hxDiff : x ∈ Q \ J := Finset.mem_sdiff.mpr ⟨hx, hxJ⟩
      rw [hQdiff] at hxDiff
      exact (Finset.mem_sdiff.mp hxDiff).1
  exact ⟨Finset.eq_of_subset_of_card_le hPsub (by omega),
    Finset.eq_of_subset_of_card_le hQsub (by omega)⟩


theorem blocks_eq_of_fixed_three {A : Finset ℕ} {t : ℤ} (hB3 : IsB3 A)
    {B C : Block} (hB : B ∈ blocks A t) (hC : C ∈ blocks A t)
    {I J : Finset ℕ} (hIB : I ⊆ B.1) (hIC : I ⊆ C.1)
    (hJB : J ⊆ B.2) (hJC : J ⊆ C.2) (hc : I.card + J.card = 3) : B = C := by
  rcases mem_blocks.mp hB with ⟨hP, hQ, hp, hq, hd, hs⟩
  rcases mem_blocks.mp hC with ⟨hP', hQ', hp', hq', _, hs'⟩
  obtain ⟨h₁, h₂⟩ := eq_parts_of_shared_three hB3 hP hQ hP' hQ' hd hp hq hp' hq'
    hIB hIC hJB hJC hc (by omega)
  exact Prod.ext h₁ h₂

end W34FourTwoFamily

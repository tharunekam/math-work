import CollisionResidual

/-! Reconstruction bounds for colored records in an integer B₃ set. -/

namespace Erdos41.ColoredCollision
open Finset

private theorem short_multisets {A : Set ℕ} (hA : Erdos41.NtupleCondition A 3)
    {a : ℕ} (ha : a ∈ A) {X Y : Multiset ℕ}
    (hX : ∀ i ∈ X, i ∈ A) (hY : ∀ i ∈ Y, i ∈ A)
    (hcard : X.card = Y.card) (hshort : X.card ≤ 3) (hs : X.sum = Y.sum) : X = Y := by
  let pad := Multiset.replicate (3 - X.card) a
  have hpad : ∀ i ∈ pad, i ∈ A := by
    intro i hi
    rw [Multiset.eq_of_mem_replicate hi]
    exact ha
  have hleft : ∀ i ∈ X + pad, i ∈ A := by
    intro i hi
    exact (Multiset.mem_add.mp hi).elim (hX i) (hpad i)
  have hright : ∀ i ∈ Y + pad, i ∈ A := by
    intro i hi
    exact (Multiset.mem_add.mp hi).elim (hY i) (hpad i)
  have hcX : (X + pad).card = 3 := by
    simp only [Multiset.card_add, pad, Multiset.card_replicate]
    omega
  have hcY : (Y + pad).card = 3 := by
    simp only [Multiset.card_add, pad, Multiset.card_replicate]
    omega
  exact add_right_cancel (hA _ _ hleft hright hcX hcY (by simp [hs]))

/-- At most three disagreeing slots are recoverable from equality of the total
if every cross-side value match identifies its coordinate. -/
theorem reconstruct {α : Type*} [Fintype α] {A : Set ℕ} (hA : Erdos41.NtupleCondition A 3)
    (L R : α → ℕ) (hL : ∀ i, L i ∈ A) (hR : ∀ i, R i ∈ A)
    (hsep : ∀ i j, L i = R j → i = j) (hs : ∑ i, L i = ∑ i, R i)
    (hshort : (univ.filter (fun i => L i ≠ R i)).card ≤ 3) : L = R := by
  classical
  let D := univ.filter (fun i => L i ≠ R i)
  have hout : ∑ i ∈ univ \ D, L i = ∑ i ∈ univ \ D, R i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hn := (Finset.mem_sdiff.mp hi).2
    simpa [D] using hn
  have hdl := Finset.sum_sdiff (s₁ := D) (Finset.subset_univ _) (f := L)
  have hdr := Finset.sum_sdiff (s₁ := D) (Finset.subset_univ _) (f := R)
  have hd : ∑ i ∈ D, L i = ∑ i ∈ D, R i := by omega
  funext i
  by_contra hne
  have hi : i ∈ D := by simp [D, hne]
  have hml : ∀ n ∈ D.val.map L, n ∈ A := by
    intro n hn
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hn
    exact hL j
  have hmr : ∀ n ∈ D.val.map R, n ∈ A := by
    intro n hn
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hn
    exact hR j
  have hm := short_multisets hA (hL i) hml hmr (by simp) (by simpa only [Multiset.card_map, Finset.card_val] using (show D.card ≤ 3 from hshort)) hd
  have hmem : L i ∈ D.val.map R := hm ▸ Multiset.mem_map.mpr ⟨i, hi, rfl⟩
  obtain ⟨j, _, he⟩ := Multiset.mem_map.mp hmem
  have hij := hsep i j he.symm
  subst j
  exact hne he.symm

/-- In two colored records of the same signed imbalance, agreement outside
at most three of their oriented slots forces the records to coincide. For four
colors any five positions of the eight oriented coordinates determine the rest. -/
theorem collision_distance {ι : Type*} [Fintype ι] {A : Set ℕ} (hA : Erdos41.NtupleCondition A 3)
    (c : ℕ → ι) (u v u' v' : ι → ℕ)
    (hu : ∀ i, u i ∈ A) (hv : ∀ i, v i ∈ A)
    (hu' : ∀ i, u' i ∈ A) (hv' : ∀ i, v' i ∈ A)
    (cu : ∀ i, c (u i) = i) (cv : ∀ i, c (v i) = i)
    (cu' : ∀ i, c (u' i) = i) (cv' : ∀ i, c (v' i) = i)
    (hne : ∀ i, u i ≠ v i) (hne' : ∀ i, u' i ≠ v' i)
    (hs : (∑ i, u i) + (∑ i, v' i) = (∑ i, u' i) + (∑ i, v i))
    (hsmall : (univ.filter (fun i : ι ⊕ ι =>
       Sum.elim u v' i ≠ Sum.elim u' v i)).card ≤ 3) : u = u' ∧ v = v' := by
  classical
  have h := reconstruct hA (Sum.elim u v') (Sum.elim u' v)
    (by rintro (i | i); exacts [hu i, hv' i]) (by rintro (i | i); exacts [hu' i, hv i])
    (by
      rintro (i | i) (j | j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij
      · exact congrArg Sum.inl (by simpa only [cu, cu'] using congrArg c hij)
      · have he : i = j := by simpa only [cu, cv] using congrArg c hij
        subst j
        exact (hne i hij).elim
      · have he : i = j := by simpa only [cv', cu'] using congrArg c hij
        subst j
        exact (hne' i hij.symm).elim
      · exact congrArg Sum.inr (by simpa only [cv', cv] using congrArg c hij))
    (by simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hs) hsmall
  exact ⟨funext (fun i => congrFun h (.inl i)), funext (fun i => (congrFun h (.inr i)).symm)⟩

/-- Two injective endpoint lists contained in one finite vertex set must leave
at least one vertex unused if their total endpoint weights differ. -/
theorem strict_endpoint_budget {α : Type*} (D : Finset α) (Q : Finset ℕ)
    (p n : α → ℕ) (hp : Set.InjOn p (D : Set α)) (hn : Set.InjOn n (D : Set α))
    (hpQ : ∀ i ∈ D, p i ∈ Q) (hnQ : ∀ i ∈ D, n i ∈ Q)
    (hs : (∑ i ∈ D, p i) ≠ ∑ i ∈ D, n i) : D.card < Q.card := by
  classical
  have hpSub : D.image p ⊆ Q := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact hpQ i hi
  have hnSub : D.image n ⊆ Q := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact hnQ i hi
  have hpCard : (D.image p).card = D.card := Finset.card_image_iff.mpr hp
  have hnCard : (D.image n).card = D.card := Finset.card_image_iff.mpr hn
  by_contra! h
  have heP : D.image p = Q := Finset.eq_of_subset_of_card_le hpSub (by omega)
  have heN : D.image n = Q := Finset.eq_of_subset_of_card_le hnSub (by omega)
  have hP : (∑ z ∈ D.image p, z) = ∑ i ∈ D, p i := Finset.sum_image hp
  have hN : (∑ z ∈ D.image n, z) = ∑ i ∈ D, n i := Finset.sum_image hn
  apply hs
  rw [← hP, ← hN, heP, heN]

end Erdos41.ColoredCollision

#print axioms Erdos41.ColoredCollision.reconstruct
#print axioms Erdos41.ColoredCollision.collision_distance
#print axioms Erdos41.ColoredCollision.strict_endpoint_budget

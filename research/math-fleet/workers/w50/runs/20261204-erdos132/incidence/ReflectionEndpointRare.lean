import ReflectionCanonicalRare

namespace Erdos132.ReflectionEndpointRare
open Finset OMA.S_erdos_132
open scoped Classical BigOperators

/-- The cheapest k different positive demands have total at least k(k+1)/2.
Removing the greatest possible index avoids any sorting conventions. -/
theorem demand_sum (N : ℕ) (S : Finset ℕ) (sub : S ⊆ range N) :
    S.card*(S.card+1) ≤ 2*∑ i∈S, (i+1) := by
  induction N generalizing S with
  | zero =>
    have h : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro i hi
      have := sub hi
      simpa using this)
    simp [h]
  | succ n ih =>
    by_cases hn : n∈S
    · let T := S.erase n
      have st : T ⊆ range n := by
        intro i hi
        have h := mem_erase.mp hi
        exact mem_range.mpr (by
          have := mem_range.mp (sub h.2)
          omega)
      have ct : T.card ≤ n := by simpa using card_le_card st
      have ch : T.card+1=S.card := Finset.card_erase_add_one hn
      have sh : (∑ i∈T, (i+1))+(n+1)=∑ i∈S, (i+1) :=
        Finset.sum_erase_add S (fun i => i+1) hn
      have ht := ih T st
      rw [←ch,←sh]
      nlinarith only [ht,ct]
    · apply ih
      intro i hi
      have lt := mem_range.mp (sub hi)
      have ne : i≠n := fun he => hn (he ▸ hi)
      exact mem_range.mpr (by omega)

/-- Canonical linear rarity from the endpoint demands. The index j here is the
offset from the first endpoint rank e. Its demand is j+1 unordered off-axis
pairs whenever that distance exceeds the canonical threshold. -/
theorem sixth {A : Finset (EuclideanSpace ℝ (Fin 2))} (m e : ℕ)
    (decomp : A.card=m+e) (two : 2≤e) (M : Finset ℝ)
    (marked : M ⊆ rareDistances A) (size : e≤2*M.card+1)
    (label : ℕ→ℝ) (inj : Set.InjOn label (↑(range (m-e)) : Set ℕ))
    (frozen : ∀ i<m-e, label i∉M) (outside : ℕ→ℕ)
    (pointwise : ∀ i<m-e, label i∉rareDistances A → i+1≤outside i)
    (total : 2*(∑ i∈range (m-e), outside i) ≤ (e-1)*(e-2)) :
    A.card ≤ 6*(rareDistances A).card+1 := by
  classical
  let K := (range (m-e)).filter (fun i => label i∉rareDistances A)
  let G := range (m-e) \ K
  have sk : K ⊆ range (m-e) := filter_subset _ _
  have sg : G ⊆ range (m-e) := sdiff_subset
  have cG : G.card = (m-e)-K.card := by
    simpa only [G,card_range] using Finset.card_sdiff_of_subset sk
  have sum₁ : (∑ i∈K,(i+1)) ≤ ∑ i∈K,outside i := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hir,hin⟩ := mem_filter.mp hi
    exact pointwise i (mem_range.mp hir) hin
  have sum₂ : (∑ i∈K,outside i) ≤ ∑ i∈range (m-e),outside i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg sk
    intro i hi hn
    exact Nat.zero_le _
  have bound := (demand_sum _ K sk).trans
    ((Nat.mul_le_mul_left 2 (sum₁.trans sum₂)).trans total)
  have ck : K.card ≤ e-2 := by
    by_contra! h
    have h₀ : e-2+1 ≤ K.card := by omega
    have h₁ : e-2+2 ≤ K.card+1 := by omega
    have hh := Nat.mul_le_mul h₀ h₁
    have he : e-1=e-2+1 := by omega
    rw [he] at bound
    nlinarith only [hh,bound]
  have image_rare : G.image label ⊆ rareDistances A := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    obtain ⟨hir,hn⟩ := mem_sdiff.mp hi
    by_contra h
    exact hn (mem_filter.mpr ⟨hir,h⟩)
  have separate : Disjoint M (G.image label) := by
    apply Finset.disjoint_left.mpr
    intro d hM hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact frozen i (mem_range.mp (sg hi)) hM
  have image_card : (G.image label).card=G.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    exact inj (sg hi) (sg hj) he
  have budget := card_le_card (Finset.union_subset marked image_rare)
  rw [Finset.card_union_of_disjoint separate,image_card] at budget
  have primary := card_le_card marked
  omega

end Erdos132.ReflectionEndpointRare
#print axioms Erdos132.ReflectionEndpointRare.demand_sum
#print axioms Erdos132.ReflectionEndpointRare.sixth

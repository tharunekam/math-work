/- Append after the audited FiniteCube and the definition AvoidsEqualBlocks. -/
namespace OMA.CoinCube489584

open OMA.S_mo_489584

private theorem block_avoiding_small_face {G : Finset (Finset ℕ)} {J : Finset ℕ}
    (hsep : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B) (hcard : J.card < G.card) :
    ∃ K ∈ G, Disjoint K J := by
  classical
  by_contra hno
  have hhit (K : ↥G) : ∃ x : ↥J, (x : ℕ) ∈ (K : Finset ℕ) := by
    by_contra hmiss
    apply hno
    refine ⟨K, K.property, Finset.disjoint_left.mpr ?_⟩
    intro x hxK hxJ
    exact hmiss ⟨⟨x,hxJ⟩, hxK⟩
  choose pick hpick using hhit
  have hinj : Function.Injective pick := by
    intro K L heq
    by_contra hne
    have hKL : (K : Finset ℕ) ≠ (L : Finset ℕ) := fun h => hne (Subtype.ext h)
    have hd := hsep K K.property L L.property hKL
    have hm : (pick K : ℕ) ∈ (L : Finset ℕ) := by rw [heq]; exact hpick L
    exact Finset.disjoint_left.mp hd (hpick K) hm
  have hh : G.card ≤ J.card := by simpa using Fintype.card_le_of_injective pick hinj
  omega

/-- If every nonempty subset is low at the signed offset `v-b`, equal blocks
would give a low arithmetic progression. The exclusion may be restricted to
progressions whose step is an actual nonempty subset total of this cube. -/
theorem avoids_equal_blocks_of_no_low_progression {S : Set ℕ} (hu : UniqueSSR S)
    (hp : ∀ s ∈ S, 0 < s) (q v b : ℕ) (E : Finset ℕ) (hE : ∀ s ∈ E, s ∈ S)
    (hbound : ∀ s ∈ E, b ≤ v+s)
    (hlow : ∀ J ⊆ E, J.Nonempty → Low S q ((v+(∑ a ∈ J, a))-b))
    (hno : ∀ J ⊆ E, J.Nonempty →
      ¬ ∀ t : ℕ, Low S q (((v+(∑ a ∈ J, a))-b)+t*(∑ a ∈ J, a))) :
    AvoidsEqualBlocks E (q+2) := by
  classical
  intro d G hG hsep
  by_contra hsmall
  have hnum : q+2 ≤ G.card := by omega
  obtain ⟨K₀, hK₀⟩ := Finset.card_pos.mp (by omega : 0 < G.card)
  obtain ⟨hKsub, hKne, hKsum⟩ := hG K₀ hK₀
  obtain ⟨s, hs⟩ := hKne
  have hb := hbound s (hKsub hs)
  have he := Finset.sum_erase_add K₀ (fun a : ℕ => a) hs
  have hbase : b ≤ v+d := by omega
  have hfirst : ∀ J ⊆ E, Low S q ((v+d-b)+(∑ a ∈ J, a)) := by
    apply low_cube_of_small_subsets hu hp q (v+d-b) E hE
    intro J hJ hcard
    obtain ⟨K, hKG, hdis⟩ := block_avoiding_small_face hsep (by omega : J.card < G.card)
    obtain ⟨hsub, hne, hsum⟩ := hG K hKG
    obtain ⟨a, ha⟩ := hne
    have hpos : (K ∪ J).Nonempty := ⟨a, Finset.mem_union.mpr (Or.inl ha)⟩
    have h := hlow (K ∪ J) (Finset.union_subset hsub hJ) hpos
    rw [Finset.sum_union hdis, hsum] at h
    convert h using 1 <;> omega
  have hall (t : ℕ) : ∀ J ⊆ E, Low S q ((v+d-b+t*d)+(∑ a ∈ J, a)) := by
    induction t with
    | zero => simpa using hfirst
    | succ t ih =>
      have h := shift_low_cube_of_disjoint_blocks hu hp q (v+d-b+t*d) d E hE G hnum
        (fun K hK => (hG K hK).1) hsep (fun K hK => (hG K hK).2.2) ih
      simpa only [Nat.succ_mul, Nat.add_assoc] using h
  apply hno K₀ hKsub ⟨s,hs⟩
  intro t
  simpa [hKsum] using hall t ∅ (Finset.empty_subset E)

end OMA.CoinCube489584

#check OMA.CoinCube489584.avoids_equal_blocks_of_no_low_progression
#print axioms OMA.CoinCube489584.avoids_equal_blocks_of_no_low_progression

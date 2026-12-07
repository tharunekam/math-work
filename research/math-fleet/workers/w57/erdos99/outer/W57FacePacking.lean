import Mathlib

open Finset
open scoped Classical BigOperators

namespace W57.FacePacking

private theorem two_le_of_pair {α : Type*} [DecidableEq α] {A : Finset α} {a b : α}
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) : 2 ≤ A.card := by
  have hs : ({a,b} : Finset α) ⊆ A := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  simpa [hne] using Finset.card_le_card hs

/-- Each face meeting the selected triple in one or two places uses two edges out of it. -/
private theorem cross_pairs {α : Type*} [DecidableEq α] {T S : Finset α}
    (hT : T.card = 3) (hS : S.card = 3) (hmeet : ¬Disjoint S T) (hne : T ≠ S) :
    ∃ p q : α × α, p ≠ q ∧
      (p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ∈ S ∧ p.2 ∉ S) ∧
      (q.1 ∈ T ∧ q.2 ∈ T ∧ q.1 ∈ S ∧ q.2 ∉ S) := by
  have hm : ∃ a ∈ S, a ∈ T := by
    by_contra! h
    exact hmeet (Finset.disjoint_left.mpr h)
  obtain ⟨a,haS,ha⟩ := hm
  have hex : ∃ b ∈ T, b ∉ S := by
    by_contra! h
    exact hne (Finset.eq_of_subset_of_card_le h (by omega))
  obtain ⟨b,hb,hbS⟩ := hex
  have hab : a ≠ b := fun h => hbS (h ▸ haS)
  have hlt : ({a,b} : Finset α).card < T.card := by simp [hab,hT]
  obtain ⟨c,hc,hc'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hca : c ≠ a := fun h => hc' (by simp [h])
  have hcb : c ≠ b := fun h => hc' (by simp [h])
  by_cases hcS : c ∈ S
  · exact ⟨(a,b),(c,b),fun h => hca (congrArg Prod.fst h).symm,
      ⟨ha,hb,haS,hbS⟩,⟨hc,hb,hcS,hbS⟩⟩
  · exact ⟨(a,b),(a,c),fun h => hcb (congrArg Prod.snd h).symm,
      ⟨ha,hb,haS,hbS⟩,⟨ha,hc,haS,hcS⟩⟩

/-- An indexed collection of triangular faces can include the same vertex triple twice.
A fixed member meets at most fourteen members when every edge is in at most two
faces and every vertex has at most six possible neighbors. -/
theorem touched_le_fourteen {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset β) (U : β → Finset α) (N : α → Finset α)
    (hthree : ∀ f ∈ F, (U f).card = 3)
    (hdeg : ∀ f ∈ F, ∀ v ∈ U f, (N v).card ≤ 6)
    (hadj : ∀ f ∈ F, ∀ v ∈ U f, ∀ w ∈ U f, v ≠ w → w ∈ N v)
    (hcap : ∀ a b : α, a ≠ b → (F.filter (fun f => a ∈ U f ∧ b ∈ U f)).card ≤ 2)
    (f₀ : β) (hf₀ : f₀ ∈ F) :
    (F.filter (fun f => ¬Disjoint (U f₀) (U f))).card ≤ 14 := by
  classical
  let S := U f₀
  let H := F.filter (fun f => ¬Disjoint S (U f))
  let K := H.filter (fun f => U f ≠ S)
  let A := S.biUnion (fun v => ((N v) \ S).image (fun w => (v,w)))
  have hS : S.card = 3 := hthree _ hf₀
  have hN (v : α) (hv : v ∈ S) : ((N v) \ S).card ≤ 4 := by
    have hsub : S.erase v ⊆ N v := by
      intro w hw
      exact hadj _ hf₀ _ hv _ (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm
    have he := Finset.card_erase_add_one hv
    have hd := Finset.card_sdiff_add_card_eq_card hsub
    have hm : (N v) \ S ⊆ (N v) \ S.erase v := fun _ hw =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1,fun h => (mem_sdiff.mp hw).2 (mem_of_mem_erase h)⟩
    have hh := Finset.card_le_card hm
    have hb := hdeg _ hf₀ _ hv
    omega
  have hA : A.card ≤ 12 := calc
    A.card ≤ ∑ v ∈ S, (((N v) \ S).image (fun w => (v,w))).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ S, 4 := Finset.sum_le_sum fun v hv => Finset.card_image_le.trans (hN v hv)
    _ = 12 := by simp [hS]
  have inside (f : β) (hf : f ∈ F) (p : α × α)
      (hp : p.1 ∈ U f ∧ p.2 ∈ U f ∧ p.1 ∈ S ∧ p.2 ∉ S) :
      p ∈ A := by
    rcases p with ⟨v,w⟩
    have hne : v ≠ w := fun h => hp.2.2.2 (h ▸ hp.2.2.1)
    exact mem_biUnion.mpr ⟨v,hp.2.2.1,mem_image.mpr
      ⟨w,mem_sdiff.mpr ⟨hadj _ hf _ hp.1 _ hp.2.1 hne,hp.2.2.2⟩,rfl⟩⟩
  let B (f : β) := A.filter fun e => e.1 ∈ U f ∧ e.2 ∈ U f
  have hB (f : β) (hf : f ∈ K) : 2 ≤ (B f).card := by
    obtain ⟨hH,hn⟩ := mem_filter.mp hf
    obtain ⟨hF,hm⟩ := mem_filter.mp hH
    obtain ⟨p,q,hpq,hp,hq⟩ := cross_pairs (hthree _ hF) hS hm hn
    exact two_le_of_pair (mem_filter.mpr ⟨inside _ hF p hp,hp.1,hp.2.1⟩)
      (mem_filter.mpr ⟨inside _ hF q hq,hq.1,hq.2.1⟩) hpq
  have hA' (p : α × α) (hp : p ∈ A) :
      (K.filter (fun f => p.1 ∈ U f ∧ p.2 ∈ U f)).card ≤ 2 := by
    obtain ⟨v,hv,hv'⟩ := mem_biUnion.mp hp
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv'
    have hn : v ≠ w := fun h => (mem_sdiff.mp hw).2 (h ▸ hv)
    apply (Finset.card_le_card _).trans (hcap v w hn)
    intro f hf
    obtain ⟨hK,hm⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hK).1).1,hm⟩
  have hsum : 2*K.card ≤ 2*A.card := calc
    2*K.card = ∑ _ ∈ K, 2 := by simp [mul_comm]
    _ ≤ ∑ f ∈ K, (B f).card := Finset.sum_le_sum hB
    _ = ∑ f ∈ K, ∑ p ∈ A, if p.1 ∈ U f ∧ p.2 ∈ U f then 1 else 0 := by
      simp only [Finset.sum_boole,Nat.cast_id,B]
    _ = ∑ p ∈ A, ∑ f ∈ K, if p.1 ∈ U f ∧ p.2 ∈ U f then 1 else 0 := Finset.sum_comm
    _ = ∑ p ∈ A, (K.filter fun f => p.1 ∈ U f ∧ p.2 ∈ U f).card := by
      simp only [Finset.sum_boole,Nat.cast_id]
    _ ≤ ∑ _ ∈ A, 2 := Finset.sum_le_sum hA'
    _ = 2*A.card := by simp [mul_comm]
  obtain ⟨a,b,c,hab,_,_,hs⟩ := Finset.card_eq_three.mp hS
  have hsame : (H.filter (fun f => ¬U f ≠ S)).card ≤ 2 := by
    apply (Finset.card_le_card _).trans (hcap a b hab)
    intro f hf
    obtain ⟨hH,h⟩ := mem_filter.mp hf
    have he : U f = S := by simpa only [not_not] using h
    exact mem_filter.mpr ⟨(mem_filter.mp hH).1,by simp [he,hs]⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := H) (fun f => U f ≠ S)
  change K.card + _ = H.card at hsplit
  change H.card ≤ 14
  omega

/-- Greedy extraction from indexed faces, allowing a vertex triple to have two labels. -/
theorem disjoint_of_touched {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset β) (U : β → Finset α) (G : Finset β) (hGF : G ⊆ F)
    (hn : ∀ f ∈ F, (U f).Nonempty)
    (ht : ∀ f ∈ F, (F.filter (fun g => ¬Disjoint (U f) (U g))).card ≤ 14) :
    ∃ L : List (Finset α), L.Pairwise Disjoint ∧
      (∀ T ∈ L, ∃ f ∈ G, T = U f) ∧ G.card ≤ 14*L.length := by
  classical
  by_cases hg : G.Nonempty
  · obtain ⟨f,hf⟩ := hg
    let G' := G.filter fun g => Disjoint (U f) (U g)
    have hs : G' ⊆ G := Finset.filter_subset _ _
    have hnmem : f ∉ G' := by
      intro hm
      obtain ⟨x,hx⟩ := hn f (hGF hf)
      exact Finset.disjoint_left.mp (mem_filter.mp hm).2 hx hx
    have hlt : G'.card < G.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,fun he => hnmem (by rw [he]; exact hf)⟩)
    have hbad : (G.filter (fun g => ¬Disjoint (U f) (U g))).card ≤ 14 := by
      apply (Finset.card_le_card _).trans (ht f (hGF hf))
      intro x hx
      exact mem_filter.mpr ⟨hGF (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    have hsplit := Finset.card_filter_add_card_filter_not (s := G) (fun g => Disjoint (U f) (U g))
    change G'.card + _ = G.card at hsplit
    obtain ⟨L,hp,hL,hlen⟩ := disjoint_of_touched F U G' (hs.trans hGF) hn ht
    refine ⟨U f::L,List.pairwise_cons.mpr ⟨?_,hp⟩,?_,?_⟩
    · intro T hT
      obtain ⟨g,hg,rfl⟩ := hL T hT
      exact (mem_filter.mp hg).2
    · intro T hT
      rcases List.mem_cons.mp hT with rfl | hm
      · exact ⟨f,hf,rfl⟩
      · obtain ⟨g,hg,he⟩ := hL T hm
        exact ⟨g,hs hg,he⟩
    · simp only [List.length_cons]
      omega
  · have he := Finset.not_nonempty_iff_eq_empty.mp hg
    exact ⟨[],by simp,by simp,by simp [he]⟩
termination_by G.card

#print axioms touched_le_fourteen
#print axioms disjoint_of_touched

end W57.FacePacking

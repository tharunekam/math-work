import TwoRingGeometry

namespace Erdos132.TemplateCrossRarity

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum cross crossSpectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- The bipartite graph of cross pairs at distance d is a matching. -/
structure MatchingAt (A B : Finset Plane) (d : ℝ) : Prop where
  left : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, dist a b = d → dist a c = d → b = c
  right : ∀ b ∈ B, ∀ a ∈ A, ∀ c ∈ A, dist a b = d → dist c b = d → a = c

private theorem sites_ne {A B : Finset Plane} (disj : Disjoint A B)
    {a b : Plane} (ha : a ∈ A) (hb : b ∈ B) : a ≠ b :=
  fun eq => disjoint_left.mp disj ha (eq.symm ▸ hb)

private theorem reaches {A B : Finset Plane} {a b : Plane} (ha : a ∈ A) (hb : b ∈ B) :
    dist a b ∈ crossSpectrum A B :=
  mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩

theorem MatchingAt.card_le_left {A B : Finset Plane} {d : ℝ} (h : MatchingAt A B d) :
    (cross A B d).card ≤ A.card := by
  classical
  apply card_le_card_of_injOn Prod.fst
  · intro e he
    exact (mem_product.mp (mem_filter.mp he).1).1
  · rintro ⟨a,b⟩ ab ⟨c,y⟩ cy same
    change a=c at same
    subst c
    obtain ⟨pair,d₁⟩ := mem_filter.mp ab
    obtain ⟨other,d₂⟩ := mem_filter.mp cy
    obtain ⟨ha,hb⟩ := mem_product.mp pair
    exact Prod.ext rfl (h.left a ha b hb y (mem_product.mp other).2 d₁ d₂)

theorem MatchingAt.card_le_right {A B : Finset Plane} {d : ℝ} (h : MatchingAt A B d) :
    (cross A B d).card ≤ B.card := by
  classical
  apply card_le_card_of_injOn Prod.snd
  · intro e he
    exact (mem_product.mp (mem_filter.mp he).1).2
  · rintro ⟨a,b⟩ ab ⟨x,c⟩ xc same
    change b=c at same
    subst c
    obtain ⟨pair,d₁⟩ := mem_filter.mp ab
    obtain ⟨other,d₂⟩ := mem_filter.mp xc
    obtain ⟨ha,hb⟩ := mem_product.mp pair
    exact Prod.ext (h.right b hb a ha x (mem_product.mp other).1 d₁ d₂) rfl

private theorem absent_multiplicity {A : Finset Plane} {d : ℝ} (missing : d ∉ spectrum A) :
    pairMultiplicity A d = 0 := by
  classical
  have empty : (A.offDiag.filter (fun p => dist p.1 p.2=d))=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    obtain ⟨pair,eq⟩ := mem_filter.mp h
    exact missing (mem_image.mpr ⟨e,pair,eq⟩)
  change (A.offDiag.filter (fun p => dist p.1 p.2=d)).card / 2 = 0
  simp [empty]

/-- A cross length absent from both internal spectra is rare as soon as its
cross pairs form a matching. -/
theorem one_rare {A B : Finset Plane} (disj : Disjoint A B) {d : ℝ}
    (hit : d ∈ crossSpectrum A B) (missing : d ∉ spectrum A ∪ spectrum B)
    (pairs : MatchingAt A B d) : d ∈ rareDistances (A ∪ B) := by
  classical
  obtain ⟨⟨a,b⟩,h,eq⟩ := mem_image.mp hit
  obtain ⟨ha,hb⟩ := mem_product.mp h
  have realized : d ∈ spectrum (A∪B) := mem_image.mpr ⟨(a,b),mem_offDiag.mpr
    ⟨mem_union_left _ ha,mem_union_right _ hb,sites_ne disj ha hb⟩,eq⟩
  have bound := Erdos132.TwoRingGeometry.multiplicity_le_outer_add_cross A B d
    (fun h => missing (mem_union_right _ h))
  rw [absent_multiplicity (fun h => missing (mem_union_left _ h)),Nat.zero_add] at bound
  exact mem_filter.mpr ⟨realized,Erdos132.CollinearRare.realized_pos realized,
    bound.trans (pairs.card_le_left.trans (card_le_card subset_union_left))⟩

theorem cross_rare {A B : Finset Plane} (disj : Disjoint A B)
    (apart : Disjoint (crossSpectrum A B) (spectrum A ∪ spectrum B))
    (pairs : ∀ d ∈ crossSpectrum A B, 0 < d → MatchingAt A B d) :
    crossSpectrum A B ⊆ rareDistances (A∪B) := by
  intro d hd
  obtain ⟨⟨a,b⟩,h,eq⟩ := mem_image.mp hd
  obtain ⟨ha,hb⟩ := mem_product.mp h
  have positive : 0<d := eq ▸ dist_pos.mpr (sites_ne disj ha hb)
  exact one_rare disj hd (disjoint_left.mp apart hd) (pairs d hd positive)

/-- Fixing any site of the opposite part gives pairwise different lengths.
Either side can be used, so the lower bound takes their maximum. -/
theorem max_card_le_crossSpectrum {A B : Finset Plane} (disj : Disjoint A B)
    (pairs : ∀ d ∈ crossSpectrum A B, 0 < d → MatchingAt A B d)
    (nonemptyA : A.Nonempty) (nonemptyB : B.Nonempty) :
    max A.card B.card ≤ (crossSpectrum A B).card := by
  classical
  obtain ⟨a₀,ha₀⟩ := nonemptyA
  obtain ⟨b₀,hb₀⟩ := nonemptyB
  apply max_le
  · apply card_le_card_of_injOn (fun a : Plane => dist a b₀)
    · intro a ha
      exact reaches ha hb₀
    · intro a ha c hc eq
      have h := pairs (dist a b₀) (reaches ha hb₀) (dist_pos.mpr (sites_ne disj ha hb₀))
      exact h.right b₀ hb₀ a ha c hc rfl eq.symm
  · apply card_le_card_of_injOn (fun b : Plane => dist a₀ b)
    · intro b hb
      exact reaches ha₀ hb
    · intro b hb c hc eq
      have h := pairs (dist a₀ b) (reaches ha₀ hb) (dist_pos.mpr (sites_ne disj ha₀ hb))
      exact h.left a₀ ha₀ b hb c hc rfl eq.symm

theorem max_card_le {A B : Finset Plane} (disj : Disjoint A B)
    (apart : Disjoint (crossSpectrum A B) (spectrum A ∪ spectrum B))
    (pairs : ∀ d ∈ crossSpectrum A B, 0 < d → MatchingAt A B d)
    (nonemptyA : A.Nonempty) (nonemptyB : B.Nonempty) :
    max A.card B.card ≤ (rareDistances (A∪B)).card :=
  (max_card_le_crossSpectrum disj pairs nonemptyA nonemptyB).trans (card_le_card (cross_rare disj apart pairs))

end Erdos132.TemplateCrossRarity
#print axioms Erdos132.TemplateCrossRarity.MatchingAt.card_le_left
#print axioms Erdos132.TemplateCrossRarity.MatchingAt.card_le_right
#print axioms Erdos132.TemplateCrossRarity.one_rare
#print axioms Erdos132.TemplateCrossRarity.cross_rare
#print axioms Erdos132.TemplateCrossRarity.max_card_le_crossSpectrum
#print axioms Erdos132.TemplateCrossRarity.max_card_le

import ThirteenFrequency

namespace Erdos132.EndpointDeletions

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)
open Erdos132.ScarceColourCover (Plane spectrum)

theorem multiplicity_mono {A B : Finset Plane} (sub : B ⊆ A) (d : ℝ) :
    pairMultiplicity B d ≤ pairMultiplicity A d := by
  classical
  have monotone :
      (B.offDiag.filter (fun e => dist e.1 e.2 = d)) ⊆
        (A.offDiag.filter (fun e => dist e.1 e.2 = d)) := by
    intro e he
    obtain ⟨diag,eq⟩ := mem_filter.mp he
    obtain ⟨x,y,ne⟩ := mem_offDiag.mp diag
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨sub x,sub y,ne⟩,eq⟩
  have count := card_le_card monotone
  rw [← Erdos132.ThirteenFrequency.twice_frequency,← Erdos132.ThirteenFrequency.twice_frequency] at count
  omega

/-- The endpoints of an actual multiplicity-one distance each give a
distinct deletion in which the distance vanishes. -/
theorem erase_endpoints (A : Finset Plane) (d : ℝ) (one : pairMultiplicity A d = 1) :
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ dist p q = d ∧
      (∀ v, v = p ∨ v = q → spectrum (A.erase v) ⊆ (spectrum A).erase d) := by
  classical
  obtain ⟨F,count,_disjoint,split⟩ := Erdos132.ScarceColourCover.orient A d
  obtain ⟨⟨p,q⟩,single⟩ := card_eq_one.mp (count.trans one)
  subst F
  have forward : (p,q) ∈ A.offDiag.filter (fun e => dist e.1 e.2 = d) := by
    rw [← split]
    simp
  obtain ⟨diag,same⟩ := mem_filter.mp forward
  obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp diag
  refine ⟨p,hp,q,hq,ne,same,?_⟩
  intro v choice t ht
  obtain ⟨⟨x,y⟩,hxy,eq⟩ := mem_image.mp ht
  obtain ⟨hx,hy,xy⟩ := mem_offDiag.mp hxy
  obtain ⟨xv,xa⟩ := mem_erase.mp hx
  obtain ⟨yv,ya⟩ := mem_erase.mp hy
  have base : (x,y) ∈ A.offDiag := mem_offDiag.mpr ⟨xa,ya,xy⟩
  refine mem_erase.mpr ⟨?_,mem_image.mpr ⟨(x,y),base,eq⟩⟩
  intro td
  have pre : (x,y) ∈ A.offDiag.filter (fun e => dist e.1 e.2=d) :=
    mem_filter.mpr ⟨base,eq.trans td⟩
  rw [← split] at pre
  have orientation : (x=p ∧ y=q) ∨ (x=q ∧ y=p) := by
    simpa only [image_singleton,Prod.swap_prod_mk,mem_union,mem_singleton,Prod.mk.injEq] using pre
  rcases choice with rfl | rfl <;> rcases orientation with ⟨xp,yq⟩ | ⟨xq,yp⟩ <;> tauto

/-- A classified deletion property eliminates the one-edge boundary if
two of that property cannot be distinct one-point deletions of A. All
hypotheses are stated in the actual canonical spectrum and multiplicity. -/
theorem exclude_singleton_by_deletions (A : Finset Plane) (d : ℝ)
    (m k : Nat) (one : pairMultiplicity A d = 1) (levels : (spectrum A).card ≤ m+1)
    (cap : ∀ e ∈ spectrum A, e ≠ d → pairMultiplicity A e ≤ k)
    (P : Finset Plane → Prop)
    (classify : ∀ v ∈ A, (spectrum (A.erase v)).card ≤ m →
      (∀ e ∈ spectrum (A.erase v), pairMultiplicity (A.erase v) e ≤ k) → P (A.erase v))
    (overlap : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → P (A.erase p) → P (A.erase q) → False) : False := by
  classical
  obtain ⟨p,hp,q,hq,diff,eq,missingFromDeletion⟩ := erase_endpoints A d one
  have live : d ∈ spectrum A :=
    mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,diff⟩,eq⟩
  have limited : ((spectrum A).erase d).card ≤ m := by
    rw [card_erase_of_mem live]
    omega
  have good (v : Plane) (hv : v ∈ A) (v_end : v = p ∨ v = q) : P (A.erase v) := by
    have sub := missingFromDeletion v v_end
    refine classify v hv ((card_le_card sub).trans limited) ?_
    intro e he
    obtain ⟨ne,original⟩ := mem_erase.mp (sub he)
    exact (multiplicity_mono (erase_subset v A) e).trans (cap e original ne)
  exact overlap p hp q hq diff (good p hp (Or.inl rfl)) (good q hq (Or.inr rfl))

end Erdos132.EndpointDeletions

#print axioms Erdos132.EndpointDeletions.multiplicity_mono
#print axioms Erdos132.EndpointDeletions.erase_endpoints
#print axioms Erdos132.EndpointDeletions.exclude_singleton_by_deletions

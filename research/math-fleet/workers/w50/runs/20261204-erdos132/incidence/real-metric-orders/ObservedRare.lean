import OMAStatements.S_erdos_132

namespace Erdos132.ObservedRare

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def observedMultiplicity {κ : Type*} [DecidableEq κ]
    (S : Finset Plane) (code : ℝ → κ) (h : κ) : ℕ :=
  (S.offDiag.filter (fun p => code (dist p.1 p.2) = h)).card / 2

noncomputable def smallCodes {κ : Type*} [DecidableEq κ]
    (S : Finset Plane) (code : ℝ → κ) : Finset κ :=
  (S.offDiag.image (fun p => code (dist p.1 p.2))).filter
    (fun h => observedMultiplicity S code h ≤ S.card)

theorem actual_le_observed {κ : Type*} [DecidableEq κ] (S : Finset Plane)
    (code : ℝ → κ) (d : ℝ) :
    pairMultiplicity S d ≤ observedMultiplicity S code (code d) := by
  classical
  have sub : S.offDiag.filter (fun p => dist p.1 p.2 = d) ⊆
      S.offDiag.filter (fun p => code (dist p.1 p.2) = code d) := by
    intro p hp
    obtain ⟨mem,eq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem, congrArg code eq⟩
  have bound := card_le_card sub
  unfold pairMultiplicity observedMultiplicity
  omega

theorem realized_positive {S : Finset Plane} {p q : Plane}
    (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
    1 ≤ pairMultiplicity S (dist p q) := by
  classical
  have ne : (p,q) ≠ (q,p) := fun h => hne (congrArg Prod.fst h)
  have sub : ({(p,q),(q,p)} : Finset (Plane × Plane)) ⊆
      S.offDiag.filter (fun z => dist z.1 z.2 = dist p q) := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hp,hq,hne⟩,rfl⟩
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hq,hp,hne.symm⟩,dist_comm q p⟩
  have low : 2 ≤ (S.offDiag.filter (fun z => dist z.1 z.2 = dist p q)).card := by
    simpa [ne] using card_le_card sub
  unfold pairMultiplicity
  omega

/-- Every realized code with at most n pairs contains a canonical rare length. -/
theorem smallCodes_subset {κ : Type*} [DecidableEq κ] (S : Finset Plane)
    (code : ℝ → κ) : smallCodes S code ⊆ (rareDistances S).image code := by
  classical
  intro h hh
  obtain ⟨mem,limit⟩ := mem_filter.mp hh
  obtain ⟨⟨p,q⟩,hpq,eq⟩ := mem_image.mp mem
  obtain ⟨hp,hq,hne⟩ := mem_offDiag.mp hpq
  change code (dist p q) = h at eq
  refine mem_image.mpr ⟨dist p q,?_,eq⟩
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨(p,q),hpq,rfl⟩,realized_positive hp hq hne,?_⟩
  have upper := actual_le_observed S code (dist p q)
  rw [eq] at upper
  exact le_trans upper limit

theorem cardinal_lower_bound {κ : Type*} [DecidableEq κ] (S : Finset Plane)
    (code : ℝ → κ) : (smallCodes S code).card ≤ (rareDistances S).card :=
  le_trans (card_le_card (smallCodes_subset S code)) card_image_le

#print axioms actual_le_observed
#print axioms realized_positive
#print axioms smallCodes_subset
#print axioms cardinal_lower_bound

end Erdos132.ObservedRare

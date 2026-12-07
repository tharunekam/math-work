import OMAReductions.R_erdos_132_R2

namespace PinnedPencils.CentralStars

open Finset OMA.S_erdos_132
open scoped Classical BigOperators
noncomputable section

abbrev Site := EuclideanSpace ℝ (Fin 2)

/-- The sites away from the two centers. -/
def rest (A : Finset Site) (a b : Site) : Finset Site := (A.erase a).erase b

/-- Sites whose spoke from one center has length in P. -/
def spokes (U : Finset Site) (a : Site) (P : Finset ℝ) : Finset Site :=
  U.filter fun x => dist x a ∈ P

/-- Count each unordered center-incident edge of the palette once. -/
def incidentCount (U : Finset Site) (a b : Site) (P : Finset ℝ) : ℕ :=
  (spokes U a P).card + (spokes U b P).card + if dist b a ∈ P then 1 else 0

theorem double_spokes_le (U : Finset Site) {a b : Site} (ne : a ≠ b) (P : Finset ℝ) :
    (spokes U a P ∩ spokes U b P).card ≤ 2 * P.card^2 := by
  classical
  let V := spokes U a P ∩ spokes U b P
  let f := fun x : Site => (dist x a, dist x b)
  have sub : V.image f ⊆ P ×ˢ P := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    obtain ⟨xa,xb⟩ := mem_inter.mp hx
    exact mem_product.mpr ⟨(mem_filter.mp xa).2,(mem_filter.mp xb).2⟩
  have fiber : ∀ k ∈ V.image f, (V.filter fun x => f x=k).card ≤ 2 := by
    rintro ⟨r,s⟩ _
    have part : (V.filter fun x => f x=(r,s)) ⊆ V.filter (fun x => dist x a=r ∧ dist x b=s) := by
      intro x hx
      obtain ⟨hv,h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hv,Prod.mk.inj h⟩
    exact (card_le_card part).trans (OMA.R_erdos_132_R2.card_circle_inter_le_two V a b ne r s)
  have image_bound : (V.image f).card ≤ P.card^2 := by
    simpa only [card_product, sq] using card_le_card sub
  exact (card_le_mul_card_image V 2 fiber).trans (Nat.mul_le_mul_left 2 image_bound)

theorem star_union_bound (U : Finset Site) {a b : Site} (ne : a ≠ b) (P : Finset ℝ) :
    (spokes U a P).card + (spokes U b P).card ≤ U.card + 2 * P.card^2 := by
  classical
  have incl : spokes U a P ∪ spokes U b P ⊆ U := by
    intro x hx
    rcases mem_union.mp hx with h|h <;> exact (mem_filter.mp h).1
  have union := card_le_card incl
  have meet := double_spokes_le U ne P
  have balance := card_union_add_card_inter (spokes U a P) (spokes U b P)
  omega

theorem incident_le (A : Finset Site) {a b : Site} (ha : a∈A) (hb : b∈A)
    (ne : a ≠ b) (P : Finset ℝ) :
    incidentCount (rest A a b) a b P + 1 ≤ A.card + 2 * P.card^2 := by
  classical
  have one := card_erase_add_one ha
  have two := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hb⟩ : b∈A.erase a)
  have size : (rest A a b).card+2=A.card := by unfold rest; omega
  have budget := star_union_bound (rest A a b) ne P
  unfold incidentCount
  split_ifs <;> omega

/-- When the edge joining the centers is outside the palette, it contributes nothing. -/
theorem incident_le_of_absent (A : Finset Site) {a b : Site} (ha : a∈A) (hb : b∈A)
    (ne : a ≠ b) (P : Finset ℝ) (missing : dist b a ∉ P) :
    incidentCount (rest A a b) a b P + 2 ≤ A.card + 2 * P.card^2 := by
  classical
  have one := card_erase_add_one ha
  have two := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hb⟩ : b∈A.erase a)
  have size : (rest A a b).card+2=A.card := by unfold rest; omega
  have budget := star_union_bound (rest A a b) ne P
  simp only [incidentCount,if_neg missing,Nat.add_zero]
  omega

theorem two_incident_le (A : Finset Site) {a b : Site} (ha : a∈A) (hb : b∈A)
    (ne : a ≠ b) {e f : ℝ} (ef : e≠f) :
    incidentCount (rest A a b) a b {e,f} ≤ A.card + 7 := by
  have bound := incident_le A ha hb ne ({e,f} : Finset ℝ)
  have sz : ({e,f} : Finset ℝ).card=2 := by simp [ef]
  rw [sz] at bound
  omega

/-- Adding a fresh site adds precisely one unordered pair for each old point
at the given radius, including when that radius is zero. -/
theorem multiplicity_insert (U : Finset Site) (a : Site) (fresh : a∉U) (d : ℝ) :
    pairMultiplicity (insert a U) d = pairMultiplicity U d + (U.filter fun x => dist x a=d).card := by
  classical
  let Q := U.filter fun x => dist x a=d
  let E := U.offDiag.filter fun p => dist p.1 p.2=d
  let L := ({a} : Finset Site) ×ˢ Q
  let R := Q ×ˢ ({a} : Finset Site)
  have no : a∉Q := fun h => fresh (mem_filter.mp h).1
  have left : (({a} : Finset Site) ×ˢ U).filter (fun p => dist p.1 p.2=d) = L := by
    ext p
    rcases p with ⟨x,y⟩
    simp only [L,Q,mem_filter,mem_product,mem_singleton]
    constructor
    · rintro ⟨⟨rfl,hy⟩,h⟩
      exact ⟨rfl,hy,(dist_comm _ _).trans h⟩
    · rintro ⟨rfl,hy,h⟩
      exact ⟨⟨rfl,hy⟩,(dist_comm _ _).trans h⟩
  have right : (U ×ˢ ({a} : Finset Site)).filter (fun p => dist p.1 p.2=d) = R := by
    ext p
    rcases p with ⟨x,y⟩
    simp only [R,Q,mem_filter,mem_product,mem_singleton]
    constructor
    · rintro ⟨⟨hx,rfl⟩,h⟩
      exact ⟨⟨hx,h⟩,rfl⟩
    · rintro ⟨⟨hx,h⟩,rfl⟩
      exact ⟨⟨hx,rfl⟩,h⟩
  have before : Disjoint E L := by
    apply disjoint_left.mpr
    intro p hE hL
    have old := (mem_offDiag.mp (mem_filter.mp hE).1).1
    have same : p.1=a := mem_singleton.mp (mem_product.mp hL).1
    exact fresh (same ▸ old)
  have after : Disjoint (E ∪ L) R := by
    apply disjoint_left.mpr
    intro p hp hR
    have same : p.2=a := mem_singleton.mp (mem_product.mp hR).2
    rcases mem_union.mp hp with h|h
    · have old := (mem_offDiag.mp (mem_filter.mp h).1).2.1
      exact fresh (same ▸ old)
    · have old : p.2∈Q := (mem_product.mp h).2
      exact no (same ▸ old)
  have split : ((insert a U).offDiag.filter (fun p => dist p.1 p.2=d)) = (E ∪ L) ∪ R := by
    rw [offDiag_insert fresh,filter_union,filter_union,left,right]
  have lcard : L.card=Q.card := by simp [L]
  have rcard : R.card=Q.card := by simp [R]
  change ((insert a U).offDiag.filter (fun p => dist p.1 p.2=d)).card/2 = E.card/2+Q.card
  rw [split,card_union_of_disjoint after,card_union_of_disjoint before,lcard,rcard]
  omega

theorem palette_insert (U : Finset Site) {a : Site} (fresh : a∉U) (P : Finset ℝ) :
    (∑ d ∈ P, pairMultiplicity (insert a U) d) =
    (∑ d ∈ P, pairMultiplicity U d) + (spokes U a P).card := by
  classical
  have count := card_eq_sum_card_fiberwise
    (f := fun x : Site => dist x a) (s := spokes U a P) (t := P)
    (fun x hx => (mem_filter.mp hx).2)
  have cut (d : ℝ) (hd : d∈P) :
      ((spokes U a P).filter fun x => dist x a=d) = U.filter fun x => dist x a=d := by
    ext x
    simp only [spokes,mem_filter]
    constructor
    · rintro ⟨⟨h,_⟩,e⟩
      exact ⟨h,e⟩
    · rintro ⟨h,e⟩
      exact ⟨⟨h,e.symm ▸ hd⟩,e⟩
  have groups : (spokes U a P).card = ∑ d∈P, (U.filter fun x => dist x a=d).card :=
    count.trans (sum_congr rfl (fun d hd => congrArg Finset.card (cut d hd)))
  simp_rw [multiplicity_insert U a fresh]
  rw [sum_add_distrib,groups]

theorem erase_pins_exact (A : Finset Site) {a b : Site} (ha : a∈A) (hb : b∈A)
    (ne : a≠b) (P : Finset ℝ) :
    (∑ d∈P, pairMultiplicity A d) =
    (∑ d∈P, pairMultiplicity (rest A a b) d) + incidentCount (rest A a b) a b P := by
  classical
  let U := rest A a b
  have hb' : b∈A.erase a := mem_erase.mpr ⟨ne.symm,hb⟩
  have fb : b∉U := notMem_erase _ _
  have fa : a∉A.erase a := notMem_erase _ _
  have ib : insert b U = A.erase a := insert_erase hb'
  have ia : insert a (A.erase a)=A := insert_erase ha
  have first := palette_insert (A.erase a) fa P
  have second := palette_insert U fb P
  rw [ia] at first
  rw [ib] at second
  have star : (spokes (A.erase a) a P).card =
      (spokes U a P).card + if dist b a∈P then 1 else 0 := by
    have miss : b ∉ spokes U a P := fun h => fb (mem_filter.mp h).1
    rw [← ib]
    by_cases h : dist b a∈P
    · simp [spokes,filter_insert,h,miss,show b∉U.filter (fun x => dist x a ∈ P) from miss]
    · simp [spokes,filter_insert,h]
  change (∑ d∈P, pairMultiplicity A d) =
    (∑ d∈P, pairMultiplicity U d) + incidentCount U a b P
  rw [first,second,star]
  unfold incidentCount
  omega

theorem two_length_budget (A : Finset Site) {a b : Site} (ha : a∈A) (hb : b∈A)
    (ne : a≠b) {e f : ℝ} (ef : e≠f) :
    pairMultiplicity A e + pairMultiplicity A f ≤
    pairMultiplicity (rest A a b) e + pairMultiplicity (rest A a b) f + A.card + 7 := by
  classical
  have total := erase_pins_exact A ha hb ne ({e,f} : Finset ℝ)
  have outside : e ∉ ({f} : Finset ℝ) := by simpa using ef
  simp only [sum_insert outside,sum_singleton] at total
  have count := two_incident_le A ha hb ne ef
  omega

end
end PinnedPencils.CentralStars

#print axioms PinnedPencils.CentralStars.double_spokes_le
#print axioms PinnedPencils.CentralStars.star_union_bound
#print axioms PinnedPencils.CentralStars.incident_le
#print axioms PinnedPencils.CentralStars.incident_le_of_absent
#print axioms PinnedPencils.CentralStars.two_incident_le
#print axioms PinnedPencils.CentralStars.multiplicity_insert
#print axioms PinnedPencils.CentralStars.palette_insert
#print axioms PinnedPencils.CentralStars.erase_pins_exact
#print axioms PinnedPencils.CentralStars.two_length_budget

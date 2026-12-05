import PatternRestriction
import OMAStatements.S_erdos_132

namespace Erdos132.PatternMultiplicity
open Finset Erdos132.PlanarGram Erdos132.PatternSoundness Erdos132.PatternRestriction
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

/-- Squared-length colours agree exactly with the official unsquared distance classes. -/
theorem same_colour_iff {n k : ℕ} (p : Fin n → Plane) (c : Colouring n k) (x : Fin k → ℝ)
    (inj : Function.Injective x)
    (edge : ∀ i j, i < j → sqDist (p i) (p j) = x (c i j))
    {d : ℝ} (hd : 0 ≤ d) {r : Fin k} (value : d^2=x r) {i j : Fin n} (ne : i≠j) :
    label c i j = r ↔ dist (p i) (p j) = d := by
  have eq := realizes_table p c x edge i j
  change dist (p i) (p j)^2 = (if i=j then 0 else x (label c i j)) at eq
  rw [if_neg ne] at eq
  constructor
  · intro h
    exact (sq_eq_sq₀ dist_nonneg hd).mp ((eq.trans (congrArg x h)).trans value.symm)
  · intro h
    apply inj
    exact (eq.symm.trans (congrArg (fun t : ℝ => t^2) h)).trans value

/-- Numbering the sites and renaming squared distances preserves the canonical
unordered-pair multiplicity, including its division of the directed count by two. -/
theorem pair_count {n k : ℕ} (A : Finset Plane) (p : Fin n ≃ A) (c : Colouring n k)
    (x : Fin k → ℝ) (inj : Function.Injective x)
    (edge : ∀ i j, i < j → sqDist (p i).val (p j).val = x (c i j))
    {d : ℝ} (hd : 0≤d) {r : Fin k} (value : d^2=x r) :
    pairMultiplicity A d =
      Fintype.card {t : Fin n × Fin n // t.1≠t.2 ∧ label c t.1 t.2=r}/2 := by
  classical
  let point (i : Fin n) : Plane := (p i).val
  have pi : Function.Injective point := Subtype.val_injective.comp p.injective
  let E := A.offDiag.filter (fun t => dist t.1 t.2=d)
  let I := {t : Fin n × Fin n // t.1≠t.2 ∧ label c t.1 t.2=r}
  let f (t : I) : E :=
    ⟨(point t.val.1,point t.val.2),mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨(p t.val.1).property,(p t.val.2).property,pi.ne t.property.1⟩,
        (same_colour_iff point c x inj edge hd value t.property.1).mp t.property.2⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro s t h
      apply Subtype.ext
      exact Prod.ext (pi (congrArg (fun e : E => e.val.1) h))
        (pi (congrArg (fun e : E => e.val.2) h))
    · intro e
      obtain ⟨hm,he⟩ := mem_filter.mp e.property
      obtain ⟨hl,hr,hne⟩ := mem_offDiag.mp hm
      let i := p.symm ⟨e.val.1,hl⟩
      let j := p.symm ⟨e.val.2,hr⟩
      have hi : point i=e.val.1 := congrArg Subtype.val (p.apply_symm_apply ⟨_,hl⟩)
      have hj : point j=e.val.2 := congrArg Subtype.val (p.apply_symm_apply ⟨_,hr⟩)
      have ne : i≠j := fun h => hne ((hi.symm.trans (congrArg point h)).trans hj)
      have eq : dist (point i) (point j)=d := by rw [hi,hj]; exact he
      refine ⟨⟨(i,j),ne,(same_colour_iff point c x inj edge hd value ne).mpr eq⟩,?_⟩
      exact Subtype.ext (Prod.ext hi hj)
  have counts := Fintype.card_congr (Equiv.ofBijective f bij)
  change Fintype.card I = Fintype.card E at counts
  rw [Fintype.card_coe] at counts
  change E.card/2=Fintype.card I/2
  rw [counts]

/-- The row degree of any positive colour is exactly the corresponding filter
cardinality at the geometric site, as required by the ten-site reduction. -/
theorem row_count {n k : ℕ} (A : Finset Plane) (p : Fin n ≃ A) (c : Colouring n k)
    (x : Fin k → ℝ) (inj : Function.Injective x)
    (edge : ∀ i j, i < j → sqDist (p i).val (p j).val = x (c i j))
    (i : Fin n) {d : ℝ} (hd : 0<d) {r : Fin k} (value : d^2=x r) :
    (A.filter (fun z => dist (p i).val z=d)).card =
      Fintype.card {j : Fin n // i≠j ∧ label c i j=r} := by
  classical
  let point (j : Fin n) : Plane := (p j).val
  have pi : Function.Injective point := Subtype.val_injective.comp p.injective
  let E := A.filter (fun z => dist (point i) z=d)
  let I := {j : Fin n // i≠j ∧ label c i j=r}
  let f (t : I) : E := ⟨point t.val,mem_filter.mpr ⟨(p t.val).property,
    (same_colour_iff point c x inj edge hd.le value t.property.1).mp t.property.2⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (pi (congrArg (fun z : E => z.val) h))
    · intro z
      obtain ⟨hm,he⟩ := mem_filter.mp z.property
      let j := p.symm ⟨z.val,hm⟩
      have hj : point j=z.val := congrArg Subtype.val (p.apply_symm_apply ⟨_,hm⟩)
      have ne : i≠j := by
        intro h
        have h0 : dist (point i) z.val=0 := dist_eq_zero.mpr ((congrArg point h).trans hj)
        exact hd.ne' (he.symm.trans h0)
      have eq : dist (point i) (point j)=d := by rw [hj]; exact he
      exact ⟨⟨j,ne,(same_colour_iff point c x inj edge hd.le value ne).mpr eq⟩,Subtype.ext hj⟩
  have counts := Fintype.card_congr (Equiv.ofBijective f bij)
  change Fintype.card I = Fintype.card E at counts
  rw [Fintype.card_coe] at counts
  exact counts.symm

end Erdos132.PatternMultiplicity

#print axioms Erdos132.PatternMultiplicity.same_colour_iff
#print axioms Erdos132.PatternMultiplicity.pair_count
#print axioms Erdos132.PatternMultiplicity.row_count

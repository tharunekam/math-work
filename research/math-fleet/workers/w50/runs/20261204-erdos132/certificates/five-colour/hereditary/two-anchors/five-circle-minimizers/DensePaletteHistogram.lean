import PatternMultiplicity
import CollinearRare

namespace Erdos132.DensePaletteHistogram
open Finset PlanarGram PatternRestriction
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

def frequency {n k : ℕ} (c : Colouring n k) (r : Fin k) : ℕ :=
  Fintype.card {t : Fin n × Fin n // t.1≠t.2 ∧ label c t.1 t.2=r}/2

def light {n k : ℕ} (c : Colouring n k) : Finset (Fin k) :=
  univ.filter (fun r=>0<frequency c r ∧ frequency c r≤n)

/-- An exact finite palette can include unrealized slots. The official rare
cardinality is computed from the nonzero histogram entries and the actual
order n. The kernel computes the same quantity after reindexing both endpoints. -/
theorem rare_card {n k : ℕ} (A : Finset Plane) (p : Fin n ≃ A)
    (c : Colouring n k) (d : Fin k→ℝ) (inj : Function.Injective d)
    (positive : ∀r,0≤d r)
    (edge : ∀i j,i<j→dist (p i).val (p j).val=d (c i j)) :
    (rareDistances A).card=(light c).card := by
  classical
  let val (r : Fin k):=(d r)^2
  have vinj : Function.Injective val := fun u v h=>inj ((sq_eq_sq₀ (positive u) (positive v)).mp h)
  have table (i j : Fin n) (lt : i<j) : sqDist (p i).val (p j).val=val (c i j) :=
    congrArg (fun x : ℝ=>x^2) (edge i j lt)
  have weight (r : Fin k) : pairMultiplicity A (d r)=frequency c r :=
    PatternMultiplicity.pair_count A p c val vinj table (positive r) rfl
  have labelEq (i j : Fin n) (ne : i≠j) : dist (p i).val (p j).val=d (label c i j) :=
    (PatternMultiplicity.same_colour_iff (fun u=>(p u).val) c val vinj table
      (positive _) (rfl : (d (label c i j))^2=val (label c i j)) ne).mp rfl
  have card : A.card=n := by simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr p).symm
  have represented : rareDistances A=(light c).image d := by
    ext r
    constructor
    · intro observed
      obtain ⟨spectrum,low,high⟩:=mem_filter.mp observed
      obtain ⟨⟨x,y⟩,off,distR⟩:=mem_image.mp spectrum
      obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp off
      let i:=p.symm ⟨x,hx⟩
      let j:=p.symm ⟨y,hy⟩
      have ix : (p i).val=x := congrArg Subtype.val (p.apply_symm_apply ⟨_,hx⟩)
      have jy : (p j).val=y := congrArg Subtype.val (p.apply_symm_apply ⟨_,hy⟩)
      have diff : i≠j := fun h=>ne ((ix.symm.trans (congrArg (fun z=>(p z).val) h)).trans jy)
      have ren : d (label c i j)=r := by
        rw [←labelEq i j diff,ix,jy]
        exact distR
      apply mem_image.mpr
      refine ⟨label c i j,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,ren⟩
      · rw [←weight,ren];exact low
      · rw [←weight,ren,←card];exact high
    · intro observed
      obtain ⟨j,hj,rfl⟩:=mem_image.mp observed
      obtain ⟨low,high⟩:=(mem_filter.mp hj).2
      rw [←weight] at low high
      have present : 0<(A.offDiag.filter (fun v=>dist v.1 v.2=d j)).card := by
        unfold pairMultiplicity at low
        omega
      obtain ⟨v,hv⟩:=card_pos.mp present
      exact mem_filter.mpr ⟨mem_image.mpr ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2⟩,
        low,card.symm ▸ high⟩
  rw [represented,card_image_of_injective _ inj]

end Erdos132.DensePaletteHistogram
#print axioms Erdos132.DensePaletteHistogram.rare_card

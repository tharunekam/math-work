import CollinearRare

namespace Erdos132.ResidualRareTransfer
open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def count {n : ℕ} {α : Type*} (c : Fin n→Fin n→α) (h : α) : ℕ :=
  Fintype.card {t : Fin n × Fin n // t.1≠t.2 ∧ c t.1 t.2=h}/2

/-- A reduction preserving all physical equalities may merge distinct
positive lengths. The physical fibre above any one observed pair remains
bounded by the full reduced fibre. -/
theorem pair_le {n : ℕ} {α : Type*} (A : Finset Plane) (p : Fin n≃A)
    (c : Fin n→Fin n→α)
    (equal_hue : ∀ i j k l, i≠j → k≠l →
      dist (p i).val (p j).val=dist (p k).val (p l).val → c i j=c k l)
    {k l : Fin n} (ne : k≠l) :
    pairMultiplicity A (dist (p k).val (p l).val) ≤ count c (c k l) := by
  classical
  let point (i : Fin n) : Plane := (p i).val
  let d:=dist (point k) (point l)
  let E:=A.offDiag.filter (fun q=>dist q.1 q.2=d)
  let I:={t : Fin n × Fin n // t.1≠t.2 ∧ c t.1 t.2=c k l}
  have indices (z : E) :
      ∃ t:I,point t.val.1=z.val.1 ∧ point t.val.2=z.val.2 := by
    obtain ⟨off,hd⟩:=Finset.mem_filter.mp z.property
    obtain ⟨left,right,different⟩:=Finset.mem_offDiag.mp off
    let i:=p.symm ⟨z.val.1,left⟩
    let j:=p.symm ⟨z.val.2,right⟩
    have hi : point i=z.val.1 := congrArg Subtype.val (p.apply_symm_apply ⟨_,left⟩)
    have hj : point j=z.val.2 := congrArg Subtype.val (p.apply_symm_apply ⟨_,right⟩)
    have ij : i≠j:=fun eq=>different ((hi.symm.trans (congrArg point eq)).trans hj)
    have measured : dist (point i) (point j)=d := by rw [hi,hj]; exact hd
    exact ⟨⟨(i,j),ij,equal_hue i j k l ij ne measured⟩,hi,hj⟩
  choose f hf hg using indices
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    apply Prod.ext
    · exact ((hf x).symm.trans (congrArg (fun t:I=>point t.val.1) eq)).trans (hf y)
    · exact ((hg x).symm.trans (congrArg (fun t:I=>point t.val.2) eq)).trans (hg y)
  have bound:=Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe] at bound
  change E.card/2≤Fintype.card I/2
  omega

/-- Distinct reduced rare labels can each be represented by a different
actual rare distance, even when the complete real spectrum is finer. -/
theorem lower_bound {n : ℕ} {α : Type*} (A : Finset Plane) (p : Fin n≃A)
    (c : Fin n→Fin n→α)
    (equal_hue : ∀ i j k l, i≠j → k≠l →
      dist (p i).val (p j).val=dist (p k).val (p l).val → c i j=c k l)
    (hs : Finset α)
    (seen : ∀ h∈hs,∃ i j : Fin n, i≠j ∧ c i j=h)
    (small : ∀ h∈hs,count c h≤n) : hs.card≤(rareDistances A).card := by
  classical
  have pick (h:hs) := seen h.val h.property
  choose x y ne edge using pick
  let d (h:hs):=dist (p (x h)).val (p (y h)).val
  have size : A.card=n := by simpa using Fintype.card_congr p.symm
  have member (h:hs) : d h∈rareDistances A := by
    have pi : Function.Injective (fun i:Fin n => (p i).val) :=
      Subtype.val_injective.comp p.injective
    have inD : d h∈A.offDiag.image (fun q=>dist q.1 q.2) :=
      Finset.mem_image.mpr ⟨((p (x h)).val,(p (y h)).val),
        Finset.mem_offDiag.mpr ⟨(p (x h)).property,(p (y h)).property,pi.ne (ne h)⟩,rfl⟩
    have lower:=Erdos132.CollinearRare.realized_pos inD
    have upper:=pair_le A p c equal_hue (ne h)
    rw [edge h] at upper
    exact Finset.mem_filter.mpr ⟨inD,lower,upper.trans (by simpa only [size] using small h.val h.property)⟩
  let f (h:hs) : rareDistances A := ⟨d h,member h⟩
  have inj : Function.Injective f := by
    intro u v eq
    have same : d u=d v:=congrArg Subtype.val eq
    apply Subtype.ext
    exact ((edge u).symm.trans (equal_hue (x u) (y u) (x v) (y v) (ne u) (ne v) same)).trans (edge v)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

#print axioms pair_le
#print axioms lower_bound
end Erdos132.ResidualRareTransfer

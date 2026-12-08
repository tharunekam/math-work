import ElevenNineSpokeFrequency

noncomputable section
namespace Erdos132.ElevenNineFrequencyJoin
open Finset Erdos132.PlanarGram Erdos132.FieldTables
open Erdos132.NineRhombus (Site)
open Erdos132.ReflectedPattern (colour)
open Erdos132.PatternRestriction (label)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

/-- A deficiency in one measured short colour vetoes the entire root. Both
remaining sites are selected from the same eleven-point configuration. -/
theorem exclude {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ} {w : ℕ}
    (ctx : ElevenCoreContext A 9 x R) (k : Fin 4) (base cap : ℕ)
    (old : ∀ i j : Site,i<j → sqDist (x i.val) (x j.val)=
      (R (colour (k:=4) w i j).val)^2)
    (pairs : Fintype.card {t : Site×Site // t.1≠t.2 ∧ label (colour (k:=4) w) t.1 t.2=k}/2=base)
    (rows : ∀ z∈A\physicalCore 9 x,
      (Finset.univ.filter fun i : Site=>dist z (x i.val)=R k.val).card≤cap)
    (deficiency : base+2*cap+1<12) : False := by
  classical
  let C := physicalCore 9 x
  let f : Site ↪ Plane := ⟨fun i=>x i.val,by
    intro i j eq
    apply Fin.ext
    by_contra ne
    exact ctx.distinct _ i.isLt _ j.isLt ne eq⟩
  have mem (i : Site) : f i∈C := mem_physicalCore.mpr ⟨i.val,i.isLt,rfl⟩
  have onto (p : Plane) (hp : p∈C) : ∃i : Site,f i=p := by
    obtain ⟨i,hi,h⟩ := mem_physicalCore.mp hp
    exact ⟨⟨i,hi⟩,h⟩
  let g : Site → C := fun i=>⟨f i,mem i⟩
  have gi : Function.Injective g := fun i j eq=>f.injective (congrArg Subtype.val eq)
  have gs : Function.Surjective g := by
    intro p
    obtain ⟨i,hi⟩ := onto p.val p.property
    exact ⟨i,Subtype.ext hi⟩
  let e : Site ≃ C := Equiv.ofBijective g ⟨gi,gs⟩
  have nC : C.card=9 := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr e).symm
  have two : (A\C).card=2 := by rw [card_sdiff_of_subset ctx.inSet,ctx.size,nC]
  have measured (i j : Site) (lt : i<j) :
      sqDist (e i).val (e j).val=(R (colour (k:=4) w i j).val)^2 := old i j lt
  have count : pairMultiplicity C (R k.val)=base :=
    (Erdos132.PatternMultiplicity.pair_count C e (colour (k:=4) w)
      (fun r : Fin 4=>(R r.val)^2) ctx.square_injective measured
      (ctx.nonneg k.val k.isLt.le) (r:=k) rfl).trans pairs
  have bounds (z : Plane) (outside : z∈A\C) : (Erdos132.FrequentInsertion.row C z (R k.val)).card≤cap := by
    let ids := Finset.univ.filter fun i : Site=>dist z (f i)=R k.val
    have eq : Erdos132.FrequentInsertion.row C z (R k.val)=ids.image f := by
      ext u
      constructor
      · intro hu
        obtain ⟨cu,len⟩ := Finset.mem_filter.mp hu
        obtain ⟨i,ui⟩ := onto u cu
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨mem_univ _,ui.symm ▸ len⟩,ui⟩
      · intro hu
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_filter.mpr ⟨mem i,(Finset.mem_filter.mp hi).2⟩
    rw [eq]
    exact Finset.card_image_le.trans (rows z outside)
  have h := Erdos132.ElevenNineCircumradius.add_two ctx.inSet two (R k.val) cap bounds
  have popular := ctx.popular k.val k.isLt
  rw [count] at h
  omega

end Erdos132.ElevenNineFrequencyJoin
#print axioms Erdos132.ElevenNineFrequencyJoin.exclude

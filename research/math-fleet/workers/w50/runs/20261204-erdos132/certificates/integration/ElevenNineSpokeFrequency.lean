import ElevenNineSpokeCap
import FrequentInsertion
import PatternMultiplicity

noncomputable section
namespace Erdos132.ElevenNineCircumradius
open Finset Erdos132.PlanarGram Erdos132.FieldTables
open Erdos132.NineRhombus (Site)
open Erdos132.NineCoreSpectra (root5524)
open Erdos132.ReflectedPattern (colour)
open Erdos132.PatternRestriction (label)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

/-- With precisely two outsiders, a bound b on every exterior spoke row adds
at most 2b+1 unordered pairs, including the edge connecting the two outsiders. -/
theorem add_two {A C : Finset Plane} (sub : C⊆A) (two : (A\C).card=2) (d : ℝ)
    (b : ℕ) (cap : ∀ p∈A\C,(Erdos132.FrequentInsertion.row C p d).card≤b) :
    pairMultiplicity A d≤pairMultiplicity C d+2*b+1 := by
  classical
  obtain ⟨p,q,pq,rest⟩ := Finset.card_eq_two.mp two
  have pp : p∈A\C := by rw [rest]; simp
  have qq : q∈A\C := by rw [rest]; simp
  have total : A=insert p (insert q C) := by
    calc
      A=(A\C)∪C := (sdiff_union_of_subset sub).symm
      _=insert p (insert q C) := by rw [rest]; ext z; simp [or_assoc]
  have qrow := cap q qq
  have prow := cap p pp
  have step := Erdos132.FrequentInsertion.insert_le C q d
  have last := Erdos132.FrequentInsertion.insert_le (insert q C) p d
  have upper : (Erdos132.FrequentInsertion.row (insert q C) p d).card≤
      (Erdos132.FrequentInsertion.row C p d).card+1 := by
    unfold Erdos132.FrequentInsertion.row
    rw [Finset.filter_insert]
    split
    · exact Finset.card_insert_le _ _
    · omega
  rw [total]
  omega

private theorem core_count :
    Fintype.card {t : Site×Site // t.1≠t.2 ∧
      label (colour (k:=4) root5524) t.1 t.2=(1 : Fin 4)}/2=4 := by
  decide +kernel

/-- Direct contradiction for an actual eleven-site set containing catalogue
root 5524. Its second radius occurs at most 4 + 3 + 3 + 1 = 11 times. -/
theorem no_5524 {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ}
    (ctx : ElevenCoreContext A 9 x R)
    (old : ∀ i j : Site,i<j → sqDist (x i.val) (x j.val)=
      (R (colour (k:=4) root5524 i j).val)^2) : False := by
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
      sqDist (e i).val (e j).val=(R (colour (k:=4) root5524 i j).val)^2 := old i j lt
  have count : pairMultiplicity C (R 1)=4 := by
    have h := Erdos132.PatternMultiplicity.pair_count C e (colour (k:=4) root5524)
      (fun r : Fin 4=>(R r.val)^2) ctx.square_injective measured
      (ctx.nonneg 1 (by decide)) (r:=(1:Fin 4)) rfl
    exact h.trans core_count
  have rows (p : Plane) : (Erdos132.FrequentInsertion.row C p (R 1)).card≤3 := by
    let ids := Finset.univ.filter fun i : Site=>dist p (f i)=R 1
    have eq : Erdos132.FrequentInsertion.row C p (R 1)=ids.image f := by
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
    exact Finset.card_image_le.trans (spoke_cap f (ctx.positive 3 (by decide)) old p)
  have bound := add_two ctx.inSet two (R 1) 3 (fun p _=>rows p)
  have pop := ctx.popular 1 (by decide)
  rw [count] at bound
  omega

end Erdos132.ElevenNineCircumradius
#print axioms Erdos132.ElevenNineCircumradius.add_two
#print axioms Erdos132.ElevenNineCircumradius.no_5524

import FieldPhysicalPage19
import FieldCatalogueEmbedding
import FieldSpokePlaneComplete

noncomputable section
namespace Erdos132.ElevenRoot5522
open Finset Erdos132.FieldTables Erdos132.FieldTables.CatalogueWord
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldSpoke (Model)
open Erdos132.FieldSpoke.PlaneFrame
open Erdos132.FourCoefficient (eval)
open Erdos132.Coverage.Catalogue (Id)
open scoped Classical
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

/-- For the actual nine-point cubic chart, any point compatible with the
four old lengths and one fresh maximum has new squared length equal to
one scale unit. An old squared length is three scale units. -/
theorem root_excluded : RootExcluded 9 (word 9 (5522 : Id)) := by
  have lookup : word 9 (5522 : Id)=Erdos132.ElevenSpectrum.Root5522.spectrum.word := by decide +kernel
  rw [lookup]
  intro A x R ctx core
  let m := Erdos132.FieldSpoke.Data.r5522_0
  obtain ⟨s,t,sp,root,real,scale⟩ := Erdos132.FieldReparam.Gram.physical_5522 x
    (fun k : Fin 4=>(R k.val)^2) ctx.square_injective ctx.square_positive core
  let D := (R 4)^2/s
  let old := m.palette.map (fun v=>eval v t)
  have plen : m.palette.length=4 := rfl
  have entry (i : Fin 4) : eval (m.palette.getD i.val Erdos132.FieldSpoke.zero) t=(R i.val)^2/s := by
    apply (eq_div_iff sp.ne').mpr
    rw [mul_comm]
    exact (scale i).symm
  have values (y : ℝ) : y∈old ↔ ∃i : Fin 4,y=(R i.val)^2/s := by
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      obtain ⟨i,hi,atI⟩ := List.mem_iff_getElem.mp hv
      let a : Fin 4 := ⟨i,by simpa only [plen] using hi⟩
      have val : m.palette.getD i Erdos132.FieldSpoke.zero=v := by
        simpa [List.getD_eq_getElem?_getD,hi] using atI
      exact ⟨a,by simpa only [a,val] using entry a⟩
    · rintro ⟨i,rfl⟩
      have hi : i.val<m.palette.length := plen.symm ▸ i.isLt
      exact List.mem_map.mpr ⟨m.palette.getD i.val Erdos132.FieldSpoke.zero,
        List.mem_iff_getElem.mpr ⟨i.val,hi,by simp [List.getD_eq_getElem?_getD,hi]⟩,entry i⟩
  have ltSq (i : Fin 4) : (R i.val)^2<(R 4)^2 := by
    have h := ctx.top i.val i.isLt
    have pos := ctx.positive i.val i.isLt
    nlinarith [mul_pos (sub_pos.mpr h) (add_pos (pos.trans h) pos)]
  have cs := core_card ctx
  obtain ⟨p,pa,out⟩ : ∃ p∈A,p∉physicalCore 9 x := by
    by_contra! all
    have le := Finset.card_le_card (show A⊆physicalCore 9 x from fun _ h=>all _ h)
    rw [ctx.size,cs] at le
    omega
  have mem (i : ℕ) (hi : i<m.n) : x i∈physicalCore 9 x := mem_physicalCore.mpr ⟨i,hi,rfl⟩
  have ne (i : ℕ) (hi : i<m.n) : p≠x i := fun e=>out (e.symm ▸ mem i hi)
  have coeffs := Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5522_0
  have ch : Chart m s t x :=
    ⟨sp.ne',root,Erdos132.FourCoefficient.Normalized.irreducible2,real,coeffs.1,
      fun g hg=>(coeffs.2 g hg).1,Erdos132.FieldSpoke.Data.r5522_0_covered⟩
  have ext : Exterior m s t D x p := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      exact div_ne_zero (Erdos132.PlanarGram.sqDist_pos (ne i hi)).ne' sp.ne'
    · intro has
      obtain ⟨i,same⟩ := (values D).mp has
      change (R 4)^2/s=(R i.val)^2/s at same
      have eq : (R 4)^2=(R i.val)^2 := by
        field_simp [sp.ne'] at same
        exact same
      exact (ltSq i).ne eq.symm
    · obtain ⟨q,hq,dist_eq⟩ := diameter_neighbour ctx.inSet ctx.maximal pa out
      obtain ⟨i,hi,rfl⟩ := mem_physicalCore.mp hq
      exact ⟨i,hi,by simp only [length,sqDist,dist_eq,D]⟩
    · intro i hi
      obtain ⟨k,hk,dist_eq⟩ := ctx.measured p pa (x i) (ctx.inSet (mem i hi)) (ne i hi)
      by_cases last : k=4
      · exact Or.inr (by simp only [length,sqDist,dist_eq,last,D])
      · apply Or.inl
        apply (values _).mpr
        exact ⟨⟨k,by omega⟩,by simp only [length,sqDist,dist_eq]⟩
  obtain ⟨g,member,_,eq⟩ := every_exterior_recognized sp ch ext ctx.distinct none
    Erdos132.FieldTables.anchors_5522_0 Erdos132.FieldTables.binding_5522_0
  let one : Erdos132.FieldSpoke.RadiusGroup := ⟨[0x4924924],⟨27,0,0,0⟩,⟨27,0,0,0⟩⟩
  have fixed : g=one := List.mem_singleton.mp member
  rw [fixed] at eq
  norm_num [one,eval] at eq
  have done : (R 4)^2=s := by
    have d : D=1 := by linarith only [eq]
    have h := (div_eq_iff sp.ne').mp d
    simpa only [one_mul] using h
  have old_three : (R 0)^2=s*3 := by
    simpa [Erdos132.FieldSpoke.Data.r5522_0,eval] using scale (0:Fin 4)
  have upper := ltSq (0:Fin 4)
  change (R 0)^2<(R 4)^2 at upper
  linarith only [old_three,done,upper,sp]

theorem excluded_5522 : GlobalRootExcluded 9 (word 9 (5522 : Id)) :=
  global_of_excluded root_excluded

end Erdos132.ElevenRoot5522
#print axioms Erdos132.ElevenRoot5522.root_excluded
#print axioms Erdos132.ElevenRoot5522.excluded_5522

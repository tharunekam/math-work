import CappedElevenContext
import FieldTablesMeasured
import FieldSpokePlaneComplete

noncomputable section
namespace Erdos132.CappedEleven
open Finset Erdos132.FieldTables Erdos132.FieldTables.CatalogueWord
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldSpoke (Model RadiusGroup)
open Erdos132.FieldSpoke.PlaneFrame
open Erdos132.FieldReparam.Gram (NormalizedCore)
open Erdos132.FourCoefficient (eval)
open scoped Classical

/-- The scale, measured chart, actual exterior rays, and exact radius group of
each physical outside site are retained for pairwise consistency checks. -/
theorem measured {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ}
    {m : Model} {q : Erdos132.FieldQuota.Root} (ctx : Context A m.n x R)
    (reg : Registered m q) (size : 0<m.n) (plen : m.palette.length=4)
    (norm : NormalizedCore m x (fun k=>(R k.val)^2)) :
    ∃ s t : ℝ, 0<s ∧ Chart m s t x ∧
      (∀p∈A\physicalCore m.n x,Exterior m s t ((R 4)^2/s) x p) ∧
      Set.InjOn (physicalWord m s t x) (↑(A\physicalCore m.n x) : Set Plane) ∧
      (∀p∈A\physicalCore m.n x,InMeasuredGroup m s t ((R 4)^2/s) x p) ∧
      (∀ i : Fin 4, (R i.val)^2=s*eval (m.palette.getD i.val Erdos132.FieldSpoke.zero) t) := by
  classical
  obtain ⟨s,t,sp,root,real,scale⟩ := norm
  obtain ⟨fieldOK,_,_,irr,_,special,cover,bind⟩ := reg
  let D := (R 4)^2/s
  let old := m.palette.map (fun v=>eval v t)
  let sites := A\physicalCore m.n x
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
      have hi : i.val<m.palette.length := by rw [plen]; exact i.isLt
      exact List.mem_map.mpr ⟨m.palette.getD i.val Erdos132.FieldSpoke.zero,
        List.mem_iff_getElem.mpr ⟨i.val,hi,by simp [List.getD_eq_getElem?_getD,hi]⟩,entry i⟩
  have mem (i : ℕ) (hi : i<m.n) : x i∈physicalCore m.n x := mem_physicalCore.mpr ⟨i,hi,rfl⟩
  have coeffs := Erdos132.FieldSpoke.AnchorCover.coefficients cover
  have ch : Chart m s t x := ⟨sp.ne',root,irr,real,coeffs.1,fun g hg=>(coeffs.2 g hg).1,fieldOK⟩
  have exterior (p : Plane) (hp : p∈sites) : Exterior m s t D x p := by
    obtain ⟨inside,out⟩ := Finset.mem_sdiff.mp hp
    have ne (i : ℕ) (hi : i<m.n) : p≠x i := fun e=>out (e.symm ▸ mem i hi)
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      exact div_ne_zero (Erdos132.PlanarGram.sqDist_pos (ne i hi)).ne' sp.ne'
    · intro has
      obtain ⟨i,same⟩ := (values D).mp has
      change (R 4)^2/s=(R i.val)^2/s at same
      have eq : (R 4)^2=(R i.val)^2 := by
        field_simp [sp.ne'] at same
        exact same
      have lt := ctx.top i.val i.isLt
      have positive := ctx.positive i.val i.isLt
      nlinarith [mul_pos (sub_pos.mpr lt) (add_pos (positive.trans lt) positive)]
    · obtain ⟨y,hy,d⟩ := diameter_neighbour ctx.inSet ctx.maximal inside out
      obtain ⟨i,hi,rfl⟩ := mem_physicalCore.mp hy
      exact ⟨i,hi,by simp only [length,sqDist,d,D]⟩
    · intro i hi
      obtain ⟨k,hk,ds⟩ := ctx.measured p inside (x i) (ctx.inSet (mem i hi)) (ne i hi)
      by_cases last : k=4
      · exact Or.inr (by simp only [length,sqDist,ds,last,D])
      · apply Or.inl
        apply (values _).mpr
        exact ⟨⟨k,by omega⟩,by simp only [length,sqDist,ds]⟩
  exact ⟨s,t,sp,ch,exterior,word_injective_from_certificate sites sp ch plen exterior size cover bind,
    (fun p hp=>every_exterior_recognized sp ch (exterior p hp) ctx.distinct special cover bind),scale⟩

def bank (m : Model) : Finset ℕ := (m.groups.flatMap fun g=>g.words).toFinset

theorem insufficient {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ}
    {m : Model} {q : Erdos132.FieldQuota.Root} (ctx : Context A m.n x R)
    (reg : Registered m q) (size : 0<m.n) (plen : m.palette.length=4)
    (norm : NormalizedCore m x (fun k=>(R k.val)^2)) (few : (bank m).card<11-m.n) : False := by
  classical
  obtain ⟨s,t,_,_,_,inj,rec,_⟩ := measured ctx reg size plen norm
  let w := physicalWord m s t x
  have maps (p : Plane) (hp : p∈A\physicalCore m.n x) : w p∈bank m := by
    obtain ⟨g,hg,word,_⟩ := rec p hp
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g,hg,word⟩)
  let O := A\physicalCore m.n x
  have outside_size : O.card=11-m.n := by
    dsimp only [O]
    rw [card_sdiff_of_subset ctx.inSet,ctx.size,core_card ctx]
  have sub : O.image w⊆bank m := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    exact maps z hz
  have le := card_le_card sub
  rw [Finset.card_image_of_injOn inj,outside_size] at le
  omega


/-- Every outside point has a distinct spoke word in the same radius group.
This uses the actual distance to its diameter neighbour to identify the group. -/
theorem small_groups {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ}
    {m : Model} {q : Erdos132.FieldQuota.Root} (ctx : Context A m.n x R)
    (reg : Registered m q) (positive : 0<m.n) (plen : m.palette.length=4)
    (norm : NormalizedCore m x (fun k=>(R k.val)^2))
    (few : m.groups.all (fun g=>decide (g.words.toFinset.card<11-m.n))=true)
    (short : m.n<11) : False := by
  classical
  obtain ⟨s,t,_,ch,_,inj,rec,_⟩ := measured ctx reg positive plen norm
  let O := A\physicalCore m.n x
  have size : O.card=11-m.n := by
    dsimp only [O]
    rw [card_sdiff_of_subset ctx.inSet,ctx.size,core_card ctx]
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<O.card by omega)
  obtain ⟨g,hg,_,gval⟩ := rec p hp
  obtain ⟨_,_,_,_,_,_,cover,_⟩ := reg
  have cf := Erdos132.FieldSpoke.AnchorCover.coefficients cover
  have sep : Erdos132.FieldSpoke.separated m m.groups=true := by
    have h := ch.checked
    unfold Erdos132.FieldSpoke.Model.check at h
    simp only [Bool.and_eq_true] at h
    tauto
  let f := physicalWord m s t x
  have sub : O.image f⊆g.words.toFinset := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨k,hk,word,hval⟩ := rec u hu
    have eq := Erdos132.FieldSpoke.same_group_of_measured_radius ch.root ch.irreducible sep hk hg
      (cf.2 k hk) (cf.2 g hg) hval gval
    subst k
    exact List.mem_toFinset.mpr word
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,size] at bound
  have limit : g.words.toFinset.card<11-m.n := of_decide_eq_true (List.all_eq_true.mp few g hg)
  omega

end Erdos132.CappedEleven
#print axioms Erdos132.CappedEleven.measured
#print axioms Erdos132.CappedEleven.insufficient
#print axioms Erdos132.CappedEleven.small_groups

import FieldCatalogueEmbedding
import FieldTablesMeasured
import FieldSpokePlaneComplete

noncomputable section
namespace Erdos132.ElevenOutsideWords
open Finset Erdos132.FieldTables Erdos132.FieldTables.CatalogueWord
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldSpoke (Model RadiusGroup)
open Erdos132.FieldSpoke.PlaneFrame
open Erdos132.FieldReparam.Gram (NormalizedCore)
open Erdos132.FourCoefficient (eval)
open scoped Classical

/-- All permitted words, over all possible fresh squared lengths. Discarding
the fresh-radius grouping only enlarges this bound on actual exterior sites. -/
def bank (m : Model) : Finset ℕ := (m.groups.flatMap fun g=>g.words).toFinset

/-- Map every exterior site to its own eight- or nine-entry physical spoke
word. The real measured chart supplies injectivity and the finite-table
certificate supplies membership. -/
theorem inject_words {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ}
    {m : Model} {q : Erdos132.FieldQuota.Root} (ctx : ElevenCoreContext A m.n x R)
    (reg : Registered m q) (size : 0<m.n) (plen : m.palette.length=4)
    (norm : NormalizedCore m x (fun k=>(R k.val)^2)) :
    ∃ w : Plane→ℕ,Set.InjOn w (↑(A\physicalCore m.n x) : Set Plane) ∧
      ∀p∈A\physicalCore m.n x,w p∈bank m := by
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
  refine ⟨physicalWord m s t x,word_injective_from_certificate sites sp ch plen exterior size cover bind,?_⟩
  intro p hp
  obtain ⟨g,hg,word,_⟩ := every_exterior_recognized sp ch (exterior p hp) ctx.distinct special cover bind
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g,hg,word⟩)

theorem insufficient {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ}
    {m : Model} {q : Erdos132.FieldQuota.Root} (ctx : ElevenCoreContext A m.n x R)
    (reg : Registered m q) (size : 0<m.n) (plen : m.palette.length=4)
    (norm : NormalizedCore m x (fun k=>(R k.val)^2)) (few : (bank m).card<11-m.n) : False := by
  classical
  obtain ⟨w,inj,maps⟩ := inject_words ctx reg size plen norm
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

end Erdos132.ElevenOutsideWords
#print axioms Erdos132.ElevenOutsideWords.inject_words
#print axioms Erdos132.ElevenOutsideWords.insufficient

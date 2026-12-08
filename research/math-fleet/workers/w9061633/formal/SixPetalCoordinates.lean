import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

namespace E19FullSupport
open Finset

def canonicalTriple (j : Fin 6) : Finset (Fin 13) :=
  {Fin.last 12, (finProdFinEquiv (j,(0:Fin 2))).castSucc,
                 (finProdFinEquiv (j,(1:Fin 2))).castSucc}

/-- Label the six disjoint pairs of tips by consecutive pairs with the hub last. -/
theorem pencil_coordinates (S : Finset (Finset (Fin 13))) (six : S.card=6)
    (v : Fin 13) (hub : ∀ a∈S, v∈a) (two : ∀ a∈S,(a.erase v).card=2)
    (disj : (S : Set _).PairwiseDisjoint (fun a => a.erase v)) :
    ∃ e : Fin 13 ≃ Fin 13, S.image (fun a => a.map e.toEmbedding) =
      Finset.univ.image canonicalTriple := by
  classical
  let line : Fin 6 ≃ S := (Fintype.equivFinOfCardEq
    (by simpa only [Fintype.card_coe] using six : Fintype.card S=6)).symm
  let pick (j : Fin 6) : Fin 2 ≃ ((line j).val.erase v) := (Fintype.equivFinOfCardEq
    (by simpa only [Fintype.card_coe] using two _ (line j).property)).symm
  let tip (z : Fin 6 × Fin 2) : Fin 13 := ((pick z.1) z.2).val
  have mem (j : Fin 6) (t : Fin 2) : tip (j,t)∈(line j).val.erase v := ((pick j) t).property
  have diff (z : Fin 6 × Fin 2) : tip z≠v := (Finset.mem_erase.mp (mem z.1 z.2)).1
  have inj : Function.Injective tip := by
    rintro ⟨j,a⟩ ⟨k,b⟩ eq
    by_cases jk : j=k
    · subst k
      exact Prod.ext rfl ((pick j).injective (Subtype.ext eq))
    · have lines : (line j).val≠(line k).val := fun h => jk (line.injective (Subtype.ext h))
      have dis := disj (line j).property (line k).property lines
      exact False.elim (Finset.disjoint_left.mp dis (mem j a) (eq.symm ▸ mem k b))
  let fn : Fin 13 → Fin 13 := Fin.lastCases v (fun t : Fin 12 => tip (finProdFinEquiv.symm t))
  have endVal : fn (Fin.last 12)=v := Fin.lastCases_last
  have other (t : Fin 12) : fn t.castSucc = tip (finProdFinEquiv.symm t) := Fin.lastCases_castSucc _
  have one : Function.Injective fn := by
    intro x y
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => intro _; rfl
      | cast y => intro eq; exact False.elim (diff _ ((other y).symm.trans (eq.symm.trans endVal)))
    | cast x =>
      induction y using Fin.lastCases with
      | last => intro eq; exact False.elim (diff _ ((other x).symm.trans (eq.trans endVal)))
      | cast y =>
        intro eq
        exact congrArg Fin.castSucc (finProdFinEquiv.symm.injective
          (inj ((other x).symm.trans (eq.trans (other y)))))
  let coords : Fin 13 ≃ Fin 13 := Equiv.ofBijective fn one.bijective_of_finite
  have center : coords (Fin.last 12)=v := endVal
  have tipVal (j : Fin 6) (t : Fin 2) : coords (finProdFinEquiv (j,t)).castSucc=tip (j,t) := by
    change fn _=_
    rw [other,Equiv.symm_apply_apply]
  have mapped (j : Fin 6) : ((line j).val.map coords.symm.toEmbedding) = canonicalTriple j := by
    ext x
    rw [Finset.mem_map_equiv]
    change coords x∈(line j).val ↔ x∈canonicalTriple j
    constructor
    · intro hx
      by_cases h : coords x=v
      · have : x=Fin.last 12 := coords.injective (h.trans center.symm)
        simp [canonicalTriple,this]
      · have hx' : coords x∈(line j).val.erase v := Finset.mem_erase.mpr ⟨h,hx⟩
        obtain ⟨t,ht⟩ := (pick j).surjective (⟨coords x,hx'⟩ : (line j).val.erase v)
        have eq := coords.injective ((tipVal j t).trans (congrArg Subtype.val ht))
        have choices : t=0 ∨ t=1 := by omega
        rcases choices with choice|choice <;> subst t <;> simp [canonicalTriple,←eq]
    · intro hx
      simp only [canonicalTriple,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with yes|yes|yes
      · rw [yes,center]
        exact hub _ (line j).property
      · rw [yes,tipVal]
        exact Finset.mem_of_mem_erase (mem j 0)
      · rw [yes,tipVal]
        exact Finset.mem_of_mem_erase (mem j 1)
  refine ⟨coords.symm,?_⟩
  ext a
  constructor
  · rintro ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj⟩ := line.surjective (⟨b,hb⟩ : S)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,(mapped j).symm.trans
      (congrArg (fun z : S => z.val.map coords.symm.toEmbedding) hj)⟩
  · intro ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨(line j).val,(line j).property,mapped j⟩

end E19FullSupport

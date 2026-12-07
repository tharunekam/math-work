import PhysicalPaletteRealization
import Mathlib.Data.Fintype.EquivFin

namespace Erdos132.FiniteForeignPalette
open Finset Erdos132.PlanarGram Erdos132.QuadraticPaletteSites Erdos132.QuadraticPalettePlane
open scoped Classical

/-- Number the original points, preserving the ordinary marked predicate on
every pair and witnessing both colours. This model can be used for either
metric comparison or algebraic consequences of the positive conjugate. -/
theorem model (A : Finset Plane) (M : Finset ℝ) (K : Subfield ℝ) (x : ℝ)
    (size : 6≤A.card) (positive : 0<x) (zero : (0:ℝ)∉M)
    (fixed : ∃e∈A.offDiag, dist e.1 e.2∉M) (varies : ∃e∈A.offDiag, dist e.1 e.2∈M)
    (ordinary : ∀e∈A.offDiag, dist e.1 e.2∉M → sqDist e.1 e.2∈K)
    (special : ∀e∈A.offDiag, dist e.1 e.2∈M → sqDist e.1 e.2/x∈K) :
    ∃P : Model A K x,P.site=Subtype.val ∧
      (∀i j,P.colour i j=decide (dist i.val j.val∈M)) ∧
      (∀r : Bool,∃i j,i≠j ∧ P.colour i j≠r) ∧ ∃six : Fin 6→A,Function.Injective six := by
  classical
  let S := {p // p∈A}
  let tagged (i j : S) := dist i.val j.val∈M
  let colour := fun i j : S => decide (tagged i j)
  have edge {i j : S} (ne : i≠j) : (i.val,j.val)∈A.offDiag :=
    mem_offDiag.mpr ⟨i.property,j.property,fun eq => ne (Subtype.ext eq)⟩
  have fit (i j : S) (tag : tagged i j) : sqDist i.val j.val/x∈K := by
    by_cases eq : i=j
    · subst j
      exact (zero (by simpa [tagged] using tag)).elim
    · exact special (i.val,j.val) (edge eq) tag
  have ground (i j : S) (no : ¬tagged i j) : sqDist i.val j.val∈K := by
    by_cases eq : i=j
    · subst j
      simpa [sqDist] using K.zero_mem
    · exact ordinary (i.val,j.val) (edge eq) no
  let w (i j : S) : K := if t : tagged i j then ⟨sqDist i.val j.val/x,fit i j t⟩
      else ⟨sqDist i.val j.val,ground i j t⟩
  let model : Model S K x := {
    site := Subtype.val
    injective := Subtype.val_injective
    unit := 1
    unit_pos := by norm_num
    colour := colour
    symmetry := fun i j => by simp only [colour,tagged,dist_comm i.val j.val]
    weight := w
    weight_pos := fun {i j} ne => by
      have pos := sqDist_pos (fun same => ne (Subtype.ext same))
      by_cases t : tagged i j
      · simpa [w,t] using div_pos pos positive
      · simpa [w,t] using pos
    realized := fun i j => by
      by_cases t : tagged i j
      · simp [w,colour,t,lengthSq,positive.ne']
      · simp [w,colour,t,lengthSq] }
  have both : ∀r : Bool,∃i j : S,i≠j ∧ model.colour i j≠r := by
    intro r
    cases r with
    | false =>
      obtain ⟨⟨a,b⟩,he,dm⟩ := varies
      obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp he
      let i : S := ⟨a,ha⟩
      let j : S := ⟨b,hb⟩
      have m : tagged i j := dm
      exact ⟨i,j,fun eq => ne (congrArg Subtype.val eq),by simp [model,colour,m]⟩
    | true =>
      obtain ⟨⟨a,b⟩,he,dm⟩ := fixed
      obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp he
      let i : S := ⟨a,ha⟩
      let j : S := ⟨b,hb⟩
      have m : ¬tagged i j := dm
      exact ⟨i,j,fun eq => ne (congrArg Subtype.val eq),by simp [model,colour,m]⟩
  let eqv := Fintype.equivFin S
  have six_le : 6≤Fintype.card S := by simpa [S] using size
  let six := fun i : Fin 6 => eqv.symm (Fin.castLE six_le i)
  have inj : Function.Injective six := by
    intro i j eq
    exact Fin.ext (congrArg Fin.val (eqv.symm.injective eq))
  exact ⟨model,rfl,fun _ _ => rfl,both,six,inj⟩

/-- A positive, relatively foreign physical squared-distance class on a finite
set admits an actual comparison realization. The marked set contains ordinary
lengths and all algebraic hypotheses refer to their squares. -/
theorem measured (A : Finset Plane) (M : Finset ℝ) (K : Subfield ℝ) (x : ℝ)
    (size : 6≤A.card) (positive : 0<x) (foreign : x∉K) (zero : (0:ℝ)∉M)
    (fixed : ∃e∈A.offDiag, dist e.1 e.2∉M) (varies : ∃e∈A.offDiag, dist e.1 e.2∈M)
    (ordinary : ∀e∈A.offDiag, dist e.1 e.2∉M → sqDist e.1 e.2∈K)
    (special : ∀e∈A.offDiag, dist e.1 e.2∈M → sqDist e.1 e.2/x∈K) :
    ∃h : ℝ, 0<h ∧ h≠1 ∧ ∃f : Plane→Plane, ∀e∈A.offDiag,
      sqDist (f e.1) (f e.2)=if dist e.1 e.2∈M then h*sqDist e.1 e.2 else sqDist e.1 e.2 := by
  classical
  obtain ⟨P,site,colour,both,six,inj⟩ := model A M K x size positive zero fixed varies ordinary special
  obtain ⟨h,hp,ne,f,rule⟩ := PhysicalPaletteRealization.exists_comparison P positive foreign both six inj
  let g := fun p : Plane => if mem : p∈A then f ⟨p,mem⟩ else 0
  refine ⟨h,hp,ne,g,?_⟩
  rintro ⟨a,b⟩ he
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp he
  simpa [g,ha,hb,site,colour] using rule (⟨a,ha⟩:A) (⟨b,hb⟩:A)

end Erdos132.FiniteForeignPalette
#print axioms Erdos132.FiniteForeignPalette.model
#print axioms Erdos132.FiniteForeignPalette.measured

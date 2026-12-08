import GenuineCubeAllCoordinateHeavySelector
import OriginalDenseInputYieldsTruePackage

namespace E138Regularity.PhysicalProbeSampling
open Finset Complex Polynomial OMA.PhysicalPolarization E138Regularity.Higher
open scoped BigOperators

/-- Separate the actual height (coordinate zero) of the cyclic fifth cube
from the two transverse coordinates, preserving all original sites. -/
def verticalOriginalTriple (p : ℕ) : ((Fin 2 → ZMod p) × ZMod p) ≃ (Fin 3 → ZMod p) where
  toFun w := Fin.cons w.2 w.1
  invFun x := (Fin.tail x,x 0)
  left_inv w := by
    apply Prod.ext
    · funext i; rfl
    · rfl
  right_inv x := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl

private theorem original_constant_output_law {p : ℕ} {S : Set (ZMod p)}
    {u : ZMod p → ZMod p} (h : IsAddFreimanHom 6 S Set.univ u) :
    IsAddFreimanHom 6 S Set.univ (fun t (_ : Unit) => u t) := by
  let c : ZMod p →+ (Unit → ZMod p) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hc : IsAddFreimanHom 6 (Set.univ : Set (ZMod p)) Set.univ c :=
    AddHomClass.isAddFreimanHom c (fun _ _ => Set.mem_univ _)
  exact hc.comp h

/-- The actual U5 heavy set meets the input of the three-dimensional
marked-rectangle producer with genuine original mixed and height laws. -/
theorem original_fifth_cube_separate_rectangle_inputs {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℝ) (hf : ∀ x, |f x|≤1) (α : ℝ) (ap : 0<α)
    (energy : α≤𝔼 x : ZMod p, 𝔼 h : Fin 5 → ZMod p,
      ∏ w : Fin 5 → Bool, f (x+∑ j, if w j then h j else 0)) :
    ∃ (D : Finset ((Fin 2 → ZMod p) × ZMod p)) (g : (Fin 3 → ZMod p) → ZMod p),
      trimmedMass (α/2) (α/2) 3*((p:ℝ)^2*p)≤D.card ∧
      (∀ z i w, IsAddFreimanHom 6 {t | (Function.update w i t,z) ∈ D}
        Set.univ (fun t (_ : Unit) => g (Fin.cons z (Function.update w i t)))) ∧
      (∀ w, IsAddFreimanHom 6 {z | (w,z) ∈ D} Set.univ (fun z (_ : Unit) => g (Fin.cons z w))) ∧
      ∀ w z, (w,z) ∈ D → α/2≤Complex.normSq
        (𝔼 x : ZMod p, frequencyIntegrand f (g (Fin.cons z w)) ZMod.stdAddChar (Fin.cons z w) x) := by
  classical
  obtain ⟨S,g,den,laws,heavy⟩ := genuine_cube_all_coordinate_heavy_selector 2 f hf α ap energy
  let e := verticalOriginalTriple p
  let D := S.map e.symm.toEmbedding
  have mem (w : Fin 2 → ZMod p) (z : ZMod p) : (w,z) ∈ D ↔ Fin.cons z w ∈ S := by
    change (w,z) ∈ S.map e.symm.toEmbedding ↔ e (w,z) ∈ S
    constructor
    · intro h
      obtain ⟨b,hb,eq⟩ := mem_map.mp h
      have same : e.symm b=(w,z) := eq
      rwa [←same,e.apply_symm_apply]
    · intro h
      exact mem_map.mpr ⟨e (w,z),h,e.symm_apply_apply _⟩
  have horizontal (w : Fin 2 → ZMod p) (z : ZMod p) (i : Fin 2) (t : ZMod p) :
      Function.update (Fin.cons z w) i.succ t=Fin.cons z (Function.update w i t) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · by_cases same : k=i
      · subst k; simp
      · simp [Function.update,same]
  have vertical (w : Fin 2 → ZMod p) (z : ZMod p) :
      Function.update (Fin.cons 0 w) 0 z=Fin.cons z w := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp
  refine ⟨D,g,?_,?_,?_,fun w z hw => heavy _ ((mem w z).mp hw)⟩
  · simpa only [D,card_map,pow_succ (p:ℝ) 2] using den
  · intro z i w
    apply original_constant_output_law
    simpa only [mem,horizontal] using laws i.succ (Fin.cons z w)
  · intro w
    apply original_constant_output_law
    simpa only [mem,vertical] using laws 0 (Fin.cons 0 w)

end E138Regularity.PhysicalProbeSampling

import UniformRegisteredPlanarChart
import RegisteredScalarPhysicalSelector
import AnchoredFreimanLines

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.PhysicalPolarization
open scoped BigOperators

/-- The heavy selector of a genuine fourth-order real cube restricts
to a single positive original domain. Both horizontal and vertical
six-term laws hold there for that same physical scalar selector. -/
theorem original_fourth_cube_separate_heavy_selector {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℝ) (hf : ∀ x, |f x|≤1) (α : ℝ) (hp : 0<α)
    (energy : α≤𝔼 x : ZMod p, 𝔼 h : Fin 4 → ZMod p,
      ∏ w : Fin 4 → Bool, f (x+∑ j, if w j then h j else 0)) :
    let d := min 1 (trimmedMass (α/2) (α/2) 2)
    ∃ (S : Finset (Fin 2 → ZMod p)) (g : (Fin 2 → ZMod p) → ZMod p),
      d*((p:ℝ)*p)≤S.card ∧
      (∀ z, IsAddFreimanHom 6 {x : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ S}
        Set.univ (fun x => g ![x,z])) ∧
      (∀ x, IsAddFreimanHom 6 {z : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ S}
        Set.univ (fun z => g ![x,z])) ∧
      ∀ h ∈ S, α/2≤Complex.normSq (𝔼 x : ZMod p, frequencyIntegrand f (g h) ZMod.stdAddChar h x) := by
  classical
  intro d
  obtain ⟨ξ,A,mass,heavy⟩ := OMA.FiniteFourierCubes.cube_direct_frequency_seed 2 f hf hp.le energy
  let axes := [Equiv.swap (0 : Fin 2) 0,Equiv.swap (0 : Fin 2) 1]
  obtain ⟨S,sub,dense,laws⟩ := trim_all_tensor_coordinates (n:=1) f hf ξ A axes
    (by positivity : 0<α/2) (by positivity : 0<α/2) mass heavy
  have all (i : Fin 2) : FrequencyLines ξ (Equiv.swap 0 i) S := laws _ (by fin_cases i <;> simp [axes])
  let g := fun h => AddChar.zmodAddEquiv.symm (ξ h)
  have dcap : d≤trimmedMass (α/2) (α/2) 2 := min_le_right _ _
  have actual : trimmedMass (α/2) (α/2) 2*((p:ℝ)*p)≤S.card := by
    simpa only [axes,List.length_cons,List.length_nil,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      Nat.cast_pow,pow_two] using dense
  refine ⟨S,g,(mul_le_mul_of_nonneg_right dcap (by positivity)).trans actual,?_,?_,?_⟩
  · intro z
    have sel (x : ZMod p) : Function.update (![0,z] : Fin 2 → ZMod p) 0 x=![x,z] := by
      funext j; fin_cases j <;> simp
    simpa only [sel,g] using intrinsic_frequency_line_hom ξ S all 0 ![0,z]
  · intro x
    have sel (z : ZMod p) : Function.update (![x,0] : Fin 2 → ZMod p) 1 z=![x,z] := by
      funext j; fin_cases j <;> simp
    simpa only [sel,g] using intrinsic_frequency_line_hom ξ S all 1 ![x,0]
  · intro h hh
    rw [←OMA.FiniteFourierCubes.Registered.character_eq_physical_integrand]
    exact heavy h (sub hh)

end E138Regularity.Higher

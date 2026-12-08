import OriginalFourthCubeSeparateHeavySelector

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.PhysicalPolarization
open scoped BigOperators

/-- A genuine cyclic cube of every order at least three produces actual
physical scalar derivative frequencies satisfying all six-term laws
on one common positively dense original point domain. -/
theorem genuine_cube_all_coordinate_heavy_selector {p : ℕ} [Fact p.Prime]
    (n : ℕ) (f : ZMod p → ℝ) (hf : ∀ x, |f x|≤1) (α : ℝ) (ap : 0<α)
    (energy : α≤𝔼 x : ZMod p, 𝔼 h : Fin (n+3) → ZMod p,
      ∏ w : Fin (n+3) → Bool, f (x+∑ j, if w j then h j else 0)) :
    ∃ (S : Finset (Fin (n+1) → ZMod p)) (g : (Fin (n+1) → ZMod p) → ZMod p),
      trimmedMass (α/2) (α/2) (n+1)*((p:ℝ)^(n+1))≤S.card ∧
      (∀ i w, IsAddFreimanHom 6 {t : ZMod p | Function.update w i t ∈ S}
        Set.univ (fun t => g (Function.update w i t))) ∧
      ∀ h ∈ S, α/2≤Complex.normSq (𝔼 x : ZMod p, frequencyIntegrand f (g h) ZMod.stdAddChar h x) := by
  classical
  obtain ⟨ξ,A,mass,heavy⟩ := OMA.FiniteFourierCubes.cube_direct_frequency_seed (n+1) f hf ap.le energy
  let axes := List.ofFn (fun i : Fin (n+1) => Equiv.swap 0 i)
  obtain ⟨S,sub,den,laws⟩ := trim_all_tensor_coordinates f hf ξ A axes
    (by positivity : 0<α/2) (by positivity : 0<α/2) mass heavy
  have all (i : Fin (n+1)) := laws (Equiv.swap 0 i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  let g := fun h => AddChar.zmodAddEquiv.symm (ξ h)
  refine ⟨S,g,?_,fun i w => intrinsic_frequency_line_hom ξ S all i w,?_⟩
  · simpa only [axes,List.length_ofFn,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] using den
  · intro h hh
    rw [←OMA.FiniteFourierCubes.Registered.character_eq_physical_integrand]
    exact heavy h (sub hh)

end E138Regularity.Higher

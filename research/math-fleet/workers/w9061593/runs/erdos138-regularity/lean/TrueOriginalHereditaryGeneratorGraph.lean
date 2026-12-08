import TrueWeightedGraphOrthogonality
import TrueOriginalHiddenTransverse

open scoped BigOperators ComplexConjugate
open Finset Classical OMA.AP4Counting E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

private noncomputable def tupleCharacter {J Z : Type*} [Fintype J] [AddCommGroup Z] :
    (J → AddChar Z ℂ) →+ AddChar (J → Z) ℂ where
  toFun χ := {
    toFun := fun t => ∏ j, χ j (t j)
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by intro t u; simp only [Pi.add_apply,AddChar.map_add_eq_mul,prod_mul_distrib] }
  map_zero' := by ext t; simp
  map_add' := by intro χ ψ; ext t; simp only [Pi.add_apply,AddChar.add_apply,prod_mul_distrib]; rfl

private theorem tuple_character_injective {J Z : Type*} [Fintype J] [AddCommGroup Z] :
    Function.Injective (tupleCharacter (J:=J) (Z:=Z)) := by
  classical
  have single (f : J → AddChar Z ℂ) (j : J) (z : Z) : tupleCharacter f (Pi.single j z)=f j z := by
    change (∏ k : J, f k ((Pi.single j z) k))=f j z
    rw [prod_eq_single j]
    · simp
    · intro k _ ne
      simp [Pi.single_apply,ne,Ne.symm ne]
    · simp
  intro f g eq
  funext j
  ext z
  rw [←single f j z,eq,single]

/-- The hereditary simultaneous product property counts real input
quadruples for which every selected frequency satisfies its own equation. -/
theorem genuine_simultaneous_selected_quadruples {G Z J : Type*} [Fintype G] [AddCommGroup G]
    [Fintype Z] [AddCommGroup Z] [Fintype J]
    (H : J → G → Z → ℂ) (ξ : J → G → AddChar Z ℂ) (θ : G → ℝ) (amp : J → G → ℝ)
    (transverse : ∀ j t, physicalFourierAlgebra (fun h => H j h t) ≤ 1)
    (exactAmp : ∀ j h, fourierCoeff (H j h) (ξ j h)=(amp j h:ℂ))
    {γ : ℝ} (gp : 0 ≤ γ) (weight : ∀ h, 0 ≤ θ h) (visible : ∀ h, θ h ≠ 0 → ∀ j, γ ≤ amp j h) :
    (γ^(Fintype.card J)*(𝔼 h : G, θ h))^4 ≤
      𝔼 d : G, 𝔼 x : G, 𝔼 y : G, if ∀ j, ξ j (x+d)-ξ j x=ξ j (y+d)-ξ j y
        then θ x*θ (x+d)*θ y*θ (y+d) else 0 := by
  classical
  let Πχ := tupleCharacter (J:=J) (Z:=Z)
  let v (h : G) (j : J) := ξ j h
  let φ (h : G) := -(Πχ (v h))
  have phase (t : J → Z) (h : G) : φ h t=∏ j, conj (ξ j h (t j)) := by
    simp only [φ,AddChar.neg_apply,AddChar.map_neg_eq_conj]
    change conj (∏ j, ξ j h (t j))=_
    exact map_prod (starRingEnd ℂ) _ _
  have sub (u w : J → AddChar Z ℂ) : -Πχ u- -Πχ w= -Πχ (u-w) := by rw [map_sub]; abel
  have rule (d x y : G) : φ (x+d)-φ x=φ (y+d)-φ y ↔ ∀ j, ξ j (x+d)-ξ j x=ξ j (y+d)-ξ j y := by
    dsimp only [φ]
    rw [sub,sub,neg_inj,tuple_character_injective.eq_iff]
    exact funext_iff
  have ans := genuine_selected_graph_fourth_moment H ξ θ amp transverse exactAmp gp weight visible
  simp_rw [←phase] at ans
  rw [true_weighted_graph_fourth_identity] at ans
  simpa only [rule] using ans

/-- Arbitrarily many true row charts may be selected on one transverse
coordinate, at distinct physical contexts and with independently varying true
labels. The simultaneous weighted graph inequality uses the actual common
probe distribution and the uncensored original mixed-corner weights. -/
theorem true_original_hereditary_generator_graph {G I J : Type*} {m p q : ℕ} [Fintype G] [AddCommGroup G]
    [Fintype I] [Fintype J] [Fact p.Prime] [Fact q.Prime] (A : Finset ((Fin m → G) × ZMod p))
    (F : (Fin m → G) → ZMod p → (I → ZMod q)) (base : J → Fin m → G) (axis : J → Fin m)
    (u : Fin 4096 → ZMod p) (a : I → ZMod q) (b : ZMod q) (L : ℕ)
    (hit : (scalarWindow q L).Nonempty) (ξ : J → G → AddChar (ZMod p) ℂ) (θ : G → ℝ) (weight : ∀ h, 0 ≤ θ h)
    {η γ : ℝ} (ep : 0 ≤ η) (gp : 0 ≤ γ)
    (visible : ∀ x, θ x ≠ 0 → ∀ j,
      let μ := originalMarkWeight A F (Function.update (base j) (axis j) x)
      ∃ w : Fin 4096 → (I → ZMod q), (∀ k, η ≤ μ (u k,w k)) ∧
        γ ≤ ‖fourierCoeff (fun z => (originalFilteredPhysicalRow μ (zipProbe u w) a b L z:ℂ)) (ξ j x)‖) :
    ((η^4096*γ^2)^Fintype.card J*(𝔼 x : G, θ x))^4 ≤
      𝔼 d : G, 𝔼 x : G, 𝔼 y : G, if ∀ j, ξ j (x+d)-ξ j x=ξ j (y+d)-ξ j y
        then θ x*θ (x+d)*θ y*θ (y+d) else 0 := by
  classical
  let μ (j : J) (x : G) := originalMarkWeight A F (Function.update (base j) (axis j) x)
  let H (j : J) (x : G) := originalHiddenSpectrum (μ j x) u a b L
  let amp (j : J) (x : G) := (fourierCoeff (H j x) (ξ j x)).re
  apply genuine_simultaneous_selected_quadruples H ξ θ amp
    (fun j t => true_original_hidden_spectrum_transverse A F (base j) (axis j) u a b L hit t)
  · intro j x
    simp only [H,amp,hidden_spectrum_original_fourier,Complex.ofReal_re]
  · positivity
  · exact weight
  · intro x hx j
    obtain ⟨w,present,spectral⟩ := visible x hx j
    exact actual_hidden_output_modes_visible (μ j x)
      (fun t => ((original_weight_caps A F (Function.update (base j) (axis j) x)).1 t).1)
      u a b L w ep gp present _ spectral

end E138Regularity.PhysicalProbeSampling

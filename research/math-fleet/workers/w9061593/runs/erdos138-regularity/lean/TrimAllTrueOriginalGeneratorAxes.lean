import TrimTrueOriginalGeneratorAxis

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.Higher E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

noncomputable def trueGeneratorMass (Γ α : ℝ) : ℕ → ℝ
  | 0 => α
  | j+1 => originalGeneratorTrim Γ (trueGeneratorMass Γ α j)

theorem true_generator_mass_pos {Γ α : ℝ} (gp : 0<Γ) (ap : 0<α) (j : ℕ) : 0 < trueGeneratorMass Γ α j := by
  induction j with
  | zero => exact ap
  | succ j ih => simp only [trueGeneratorMass,originalGeneratorTrim]; positivity

/-- The same scalar generator map is separately Freiman on one true dense
subdomain in every requested orientation. No two coordinate trims choose
incompatible values at a retained original direction. -/
theorem trim_all_true_original_generator_axes {I : Type*} {n p q : ℕ} [Fintype I] [Fact p.Prime] [Fact q.Prime]
    (A : Finset ((Fin (n+1) → ZMod p) × ZMod p)) (F : (Fin (n+1) → ZMod p) → ZMod p → (I → ZMod q))
    (u : Fin 4096 → ZMod p) (a : I → ZMod q) (b : ZMod q) (L : ℕ) (hit : (scalarWindow q L).Nonempty)
    (S : Finset (Fin (n+1) → ZMod p)) (ξ : (Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ)
    (axes : List (Equiv.Perm (Fin (n+1)))) {η γ α : ℝ} (ep : 0<η) (gp : 0<γ) (ap : 0<α)
    (unit : η^4096*γ^2 ≤ 1) (size : α*(Fintype.card (Fin (n+1) → ZMod p):ℝ) ≤ S.card)
    (visible : ∀ x ∈ S, let μ := originalMarkWeight A F x
      ∃ w : Fin 4096 → (I → ZMod q), (∀ k, η ≤ μ (u k,w k)) ∧
        γ ≤ ‖fourierCoeff (fun z => (originalFilteredPhysicalRow μ (zipProbe u w) a b L z:ℂ)) (ξ x)‖) :
    ∃ D ⊆ S, trueGeneratorMass (η^4096*γ^2) α axes.length*(Fintype.card (Fin (n+1) → ZMod p):ℝ) ≤ D.card ∧
      ∀ e ∈ axes, FrequencyLines ξ e D := by
  classical
  induction axes with
  | nil => exact ⟨S,Subset.rfl,size,by simp⟩
  | cons e axes ih =>
    obtain ⟨D,sub,mass,laws⟩ := ih
    have gp' : 0 < η^4096*γ^2 := mul_pos (pow_pos ep _) (pow_pos gp _)
    obtain ⟨D',inner,sz,newLaw⟩ := trim_true_original_generator_axis A F u a b L hit D ξ e ep gp
      (true_generator_mass_pos gp' ap _) unit mass (fun x hx => visible x (sub hx))
    refine ⟨D',inner.trans sub,sz,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact newLaw
    · exact frequency_lines_subset inner (laws v h)

end E138Regularity.PhysicalProbeSampling

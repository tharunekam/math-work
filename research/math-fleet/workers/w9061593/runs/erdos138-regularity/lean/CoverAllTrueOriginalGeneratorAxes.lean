import ProjectedOriginalGraphCover
import TrimAllTrueOriginalGeneratorAxes

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.Higher E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

/-- In every dimension the full true generator graph has a bounded list
of separately Freiman subgraphs with a small set of exceptional projected
input contexts. The same scalar selector is fixed in all of its orientations. -/
theorem cover_all_true_original_generator_axes {I : Type*} {n p q : ℕ} [Fintype I] [Fact p.Prime] [Fact q.Prime]
    (A : Finset ((Fin (n+1) → ZMod p) × ZMod p)) (F : (Fin (n+1) → ZMod p) → ZMod p → (I → ZMod q))
    (u : Fin 4096 → ZMod p) (a : I → ZMod q) (b : ZMod q) (L : ℕ) (hit : (scalarWindow q L).Nonempty)
    (P : Finset ((Fin (n+1) → ZMod p) × AddChar (ZMod p) ℂ)) (axes : List (Equiv.Perm (Fin (n+1))))
    {η γ : ℝ} (ep : 0<η) (gp : 0<γ) (unit : η^4096*γ^2 ≤ 1)
    (visible : ∀ x ∈ P, let μ := originalMarkWeight A F x.1
      ∃ w : Fin 4096 → (I → ZMod q), (∀ k, η ≤ μ (u k,w k)) ∧
        γ ≤ ‖fourierCoeff (fun z => (originalFilteredPhysicalRow μ (zipProbe u w) a b L z:ℂ)) x.2‖)
    {T v : ℕ} (tp : 0<T) (vp : 0<v)
    (floor : (v:ℝ) ≤ trueGeneratorMass (η^4096*γ^2) ((T:ℝ)/Fintype.card (Fin (n+1) → ZMod p)) axes.length*
        Fintype.card (Fin (n+1) → ZMod p)) :
    ∃ (M : List (Finset (Fin (n+1) → ZMod p) × ((Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ)))
      (R : Finset ((Fin (n+1) → ZMod p) × AddChar (ZMod p) ℂ)), R ⊆ P ∧
      (R.image Prod.fst).card<T ∧ M.length*v ≤ P.card ∧
      (∀ s ∈ M, v ≤ s.1.card ∧ (∀ e ∈ axes, FrequencyLines s.2 e s.1) ∧ ∀ x ∈ s.1, (x,s.2 x) ∈ P) ∧
      ∀ x ∈ P, x ∈ R ∨ ∃ s ∈ M, x.1 ∈ s.1 ∧ x.2=s.2 x.1 := by
  classical
  apply cover_original_graph_by_prescribed_selectors P (fun D f => ∀ e ∈ axes, FrequencyLines f e D) vp
  intro S f many supported
  let N : ℝ := Fintype.card (Fin (n+1) → ZMod p)
  have np : 0<N := by dsimp only [N]; exact_mod_cast Fintype.card_pos
  let α : ℝ := T/N
  have ap : 0<α := div_pos (by exact_mod_cast tp) np
  have size : α*N ≤ S.card := by
    rw [show α*N=(T:ℝ) from div_mul_cancel₀ _ np.ne']
    exact_mod_cast many
  obtain ⟨D,sub,sz,laws⟩ := trim_all_true_original_generator_axes A F u a b L hit S f axes ep gp ap unit size
    (fun x hx => visible (x,f x) (supported x hx))
  exact ⟨D,sub,by exact_mod_cast floor.trans sz,laws⟩

end E138Regularity.PhysicalProbeSampling

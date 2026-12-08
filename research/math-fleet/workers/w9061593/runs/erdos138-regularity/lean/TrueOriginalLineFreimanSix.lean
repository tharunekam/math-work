import OriginalGeneratorFreimanExtraction
import TrueOriginalHereditaryGeneratorGraph

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

/-- Every prescribed generator section in the true scalar chart has an
explicitly dense order-six restriction. The restriction is taken inside
the original weighted support and keeps the chosen scalar frequencies. -/
theorem true_original_line_generator_freiman {I : Type*} {m p q : ℕ} [Fintype I] [Fact p.Prime] [Fact q.Prime]
    (A : Finset ((Fin m → ZMod p) × ZMod p))
    (F : (Fin m → ZMod p) → ZMod p → (I → ZMod q)) (base : Fin m → ZMod p) (axis : Fin m)
    (u : Fin 4096 → ZMod p) (a : I → ZMod q) (b : ZMod q) (L : ℕ)
    (hit : (scalarWindow q L).Nonempty) (S : Finset (ZMod p)) (spos : S.Nonempty)
    (ξ : ZMod p → AddChar (ZMod p) ℂ) {η γ : ℝ} (ep : 0 < η) (gp : 0 < γ)
    (unit : η^4096*γ^2 ≤ 1) (visible : ∀ x ∈ S,
      let μ := originalMarkWeight A F (Function.update base axis x)
      ∃ w : Fin 4096 → (I → ZMod q), (∀ k, η ≤ μ (u k,w k)) ∧
        γ ≤ ‖fourierCoeff (fun z => (originalFilteredPhysicalRow μ (zipProbe u w) a b L z:ℂ)) (ξ x)‖) :
    ∃ D ⊆ S, D.Nonempty ∧ IsAddFreimanHom 6 (D : Set (ZMod p)) Set.univ
      (fun x => AddChar.zmodAddEquiv.symm (ξ x)) ∧
      ((η^4096*γ^2)*density S)^1062*p ≤ 3*(2:ℝ)^290*D.card := by
  classical
  let Γ := η^4096*γ^2
  let δ := Γ*density S
  have Γp : 0 < Γ := mul_pos (pow_pos ep _) (pow_pos gp _)
  have sp := density_pos_of_nonempty S spos
  have dp : 0 < δ := mul_pos Γp sp
  have dcap : δ ≤ 1 := by
    calc
      _ ≤ 1*1 := mul_le_mul unit (density_bounds S).2 sp.le zero_le_one
      _ = 1 := one_mul 1
  have support (x : ZMod p) (hx : indicator S x ≠ 0) : x ∈ S := by
    by_contra miss
    simp [indicator,miss] at hx
  have joint := true_original_hereditary_generator_graph (J:=Unit) A F (fun _ => base) (fun _ => axis)
    u a b L hit (fun _ => ξ) (indicator S) (fun x => (indicator_bounds S x).1) ep.le gp.le
    (fun x hx _ => visible x (support x hx))
  have energy : δ^4 ≤ graphQuadEnergy S ξ := by
    rw [graph_energy_is_weighted_indicator]
    simpa only [δ,Γ,density,Fintype.card_unit,pow_one,forall_const] using joint
  have mass : δ*(p:ℝ) ≤ S.card := by
    have h : δ ≤ density S := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right unit sp.le
    rw [density_eq_card,ZMod.card] at h
    exact (le_div_iff₀ (by exact_mod_cast (Fact.out : p.Prime).pos : (0:ℝ)<p)).mp h
  exact dense_original_selector_freiman_six S ξ dp mass
    ((pow_le_pow_of_le_one dp.le dcap (by decide : 4 ≤ 8)).trans energy)

end E138Regularity.PhysicalProbeSampling

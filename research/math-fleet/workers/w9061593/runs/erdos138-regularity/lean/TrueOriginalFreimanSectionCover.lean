import ProjectedOriginalGraphCover
import TrueOriginalLineFreimanSix

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

/-- Cover every actual row-generator pair on an original prime line by a
bounded list of genuine order-six sections, except at fewer than T distinct
input contexts. Every listed section has at least u₀ original sites. -/
theorem true_original_freiman_section_cover {I : Type*} {m p q : ℕ} [Fintype I] [Fact p.Prime] [Fact q.Prime]
    (A : Finset ((Fin m → ZMod p) × ZMod p))
    (F : (Fin m → ZMod p) → ZMod p → (I → ZMod q)) (base : Fin m → ZMod p) (axis : Fin m)
    (u : Fin 4096 → ZMod p) (a : I → ZMod q) (b : ZMod q) (L : ℕ)
    (hit : (scalarWindow q L).Nonempty) (P : Finset (ZMod p × AddChar (ZMod p) ℂ))
    {η γ : ℝ} (ep : 0 < η) (gp : 0 < γ) (unit : η^4096*γ^2 ≤ 1)
    (visible : ∀ x ∈ P,
      let μ := originalMarkWeight A F (Function.update base axis x.1)
      ∃ w : Fin 4096 → (I → ZMod q), (∀ k, η ≤ μ (u k,w k)) ∧
        γ ≤ ‖fourierCoeff (fun z => (originalFilteredPhysicalRow μ (zipProbe u w) a b L z:ℂ)) x.2‖)
    (T u₀ : ℕ) (tp : 0<T) (up : 0<u₀)
    (size : 3*(2:ℝ)^290*u₀ ≤ ((η^4096*γ^2)*((T:ℝ)/p))^1062*p) :
    ∃ (models : List (Finset (ZMod p) × (ZMod p → AddChar (ZMod p) ℂ)))
      (R : Finset (ZMod p × AddChar (ZMod p) ℂ)), R ⊆ P ∧ (R.image Prod.fst).card<T ∧
        models.length*u₀ ≤ P.card ∧
        (∀ s ∈ models, u₀ ≤ s.1.card ∧ IsAddFreimanHom 6 (s.1 : Set (ZMod p)) Set.univ
          (fun x => AddChar.zmodAddEquiv.symm (s.2 x)) ∧ ∀ x ∈ s.1, (x,s.2 x) ∈ P) ∧
        ∀ x ∈ P, x ∈ R ∨ ∃ s ∈ models, x.1 ∈ s.1 ∧ x.2=s.2 x.1 := by
  classical
  apply cover_projected_original_graph P
    (fun D f => IsAddFreimanHom 6 (D : Set (ZMod p)) Set.univ (fun x => AddChar.zmodAddEquiv.symm (f x))) up
  intro R sub many
  let S := R.image Prod.fst
  have spos : S.Nonempty := card_pos.mp (tp.trans_le many)
  have existsLabel (x : ZMod p) (hx : x ∈ S) : ∃ v, (x,v) ∈ R := by
    obtain ⟨⟨y,v⟩,hr,e⟩ := mem_image.mp hx
    change y=x at e
    exact ⟨v,e ▸ hr⟩
  let ψ (x : ZMod p) := if h : x ∈ S then (existsLabel x h).choose else 0
  have inR (x : ZMod p) (hx : x ∈ S) : (x,ψ x) ∈ R := by
    simpa only [ψ,dif_pos hx] using (existsLabel x hx).choose_spec
  obtain ⟨D,ds,_,law,lower⟩ := true_original_line_generator_freiman A F base axis u a b L hit S spos ψ
    ep gp unit (fun x hx => visible (x,ψ x) (sub (inR x hx)))
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have dsiz : (T:ℝ)/p ≤ density S := by
    rw [density_eq_card,ZMod.card]
    exact div_le_div_of_nonneg_right (by exact_mod_cast many) pp.le
  have np : 0 ≤ η^4096*γ^2 := mul_nonneg (pow_nonneg ep.le _) (sq_nonneg _)
  have bounded : 3*(2:ℝ)^290*u₀ ≤ 3*(2:ℝ)^290*D.card := size.trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg np (by positivity))
      (mul_le_mul_of_nonneg_left dsiz np) 1062) pp.le).trans lower)
  have cu : (u₀:ℝ) ≤ D.card := (mul_le_mul_iff_right₀ (by positivity : 0<3*(2:ℝ)^290)).mp bounded
  exact ⟨D,ψ,by exact_mod_cast cu,law,fun x hx => inR x (ds hx)⟩

end E138Regularity.PhysicalProbeSampling

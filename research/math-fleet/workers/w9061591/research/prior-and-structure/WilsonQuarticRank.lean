import WilsonGramSamples
import WilsonGramPolynomials
import WilsonConstantJets
import WilsonCurvatureRank

namespace W9061591.MaxwellSectors
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open YangMills Maxwell W9061591.MaxwellJets W9061591.MaxwellSamples
open scoped BigOperators InnerProductSpace

noncomputable def axes : Fin 6 ≃ OrientedPair := (Fintype.equivFinOfCardEq orientedPair_card).symm

theorem realize_six {g : GaugeGroup} (B : Coordinates g) (y : Fin 6 → Color B.m) :
    ∃ A : B.Tower, ∀ i : Fin 6, (A 0).val (axes i).val.1 (axes i).val.2 0 = y i := by
  let v : OrientedPair → Color B.m := fun p => y (axes.symm p)
  let S := (constantJetEquiv B.m).symm v
  let first : B.shell 0 := ⟨S.val,(B.shell_iff 0 _).mpr ((mem_shell S.val).mp S.property)⟩
  let A : B.Tower := fun j => if h : j=0 then h.symm ▸ first else 0
  refine ⟨A,fun i => ?_⟩
  have he := congrFun ((constantJetEquiv B.m).apply_symm_apply v) (axes i)
  change S.val (axes i).val.1 (axes i).val.2 0 = v (axes i) at he
  simpa [A,first,v] using he

set_option maxHeartbeats 1000000 in
noncomputable def gramColumn {g : GaugeGroup} (B : Coordinates g) : Label → sector B 4
  | none => ⟨1,by
      constructor
      · change MvPolynomial.monomial 0 (1 : ℂ) ∈ _
        exact (MvPolynomial.monomial_mem_restrictSupport ℂ).mpr (Or.inl (by
          change Finsupp.weight (fun k : B.Key => k.1+2) 0 ≤ 4
          simp))
      · intro u A
        simp⟩
  | some p =>
    let a := axes p.val.1
    let b := axes p.val.2
    ⟨gram B a.val.1 a.val.2 b.val.1 b.val.2 (0 : Fin 0 → Spacetime) (0 : Fin 0 → Spacetime),
      gram_mem_sector (j := 0) (k := 0) B a.val.1 a.val.2 b.val.1 b.val.2 0 0⟩

theorem color_unit {g : GaugeGroup} (B : Coordinates g) (hs : g.IsSimple) :
    ∃ x : Color B.m, inner ℝ x x = 1 := by
  obtain ⟨X,hX,Y,_,br⟩ := hs.1
  rw [← B.colors] at hX
  obtain ⟨x,hx⟩ := hX
  have nx : x ≠ 0 := by
    intro h
    apply br
    rw [← hx,h,map_zero,zero_mul,mul_zero,sub_zero]
  refine ⟨‖x‖⁻¹ • x,?_⟩
  rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg x),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr nx),one_pow]

set_option maxHeartbeats 1000000 in
theorem realize_samples {g : GaugeGroup} (B : Coordinates g) (x : Color B.m)
    (hx : inner ℝ x x = 1) (r : Label) :
    ∃ A : B.Tower, ∀ i : Label, B.eval A (gramColumn B i).val = (tests r i : ℂ) := by
  obtain ⟨A,ha⟩ := realize_six B (fun i => if active r i then x else 0)
  refine ⟨A,?_⟩
  intro c
  cases c with
  | none => simp [gramColumn,tests]
  | some p =>
    change B.eval A (gram (j := 0) (k := 0) B (axes p.val.1).val.1 (axes p.val.1).val.2
      (axes p.val.2).val.1 (axes p.val.2).val.2 0 0) = (tests r (some p) : ℂ)
    rw [eval_gram,ha,ha]
    cases h₁ : active r p.val.1 <;> cases h₂ : active r p.val.2 <;> simp [tests,h₁,h₂]
    left
    have hsq : ‖x‖^2 = 1 := (real_inner_self_eq_norm_sq x).symm.trans hx
    nlinarith [norm_nonneg x]

theorem gram_independent {g : GaugeGroup} (B : Coordinates g) (hs : g.IsSimple) :
    LinearIndependent ℂ (gramColumn B) := by
  obtain ⟨x,hx⟩ := color_unit B hs
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  have zero : w=0 := by
    apply zero_of_samples
    intro r
    obtain ⟨A,ha⟩ := realize_samples B x hx r
    let evaluate : sector B 4 →ₗ[ℂ] ℂ := (B.eval A).toLinearMap.comp (sector B 4).subtype
    have hA (c : Label) : evaluate (gramColumn B c) = (tests r c : ℂ) := ha c
    have he := congrArg evaluate hw
    simpa only [map_sum,map_smul,map_zero,hA,smul_eq_mul,mul_comm] using he
  exact congrFun zero i

theorem quartic_rank {g : GaugeGroup} (B : Coordinates g) (hs : g.IsSimple) :
    22 ≤ Module.finrank ℂ (sector B 4) := by
  have : FiniteDimensional ℂ (sector B 4) := sector_finite B 4
  have h := (Module.finBasis ℂ (sector B 4)).card_le_card_of_linearIndependent (gram_independent B hs)
  simpa only [label_card,Fintype.card_fin] using h

theorem field_four_rank {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hs : g.IsSimple) (hc : HasCurvatureFieldContent T) : 22 ≤ Module.finrank ℂ (T.Field 4) := by
  obtain ⟨B,hB⟩ := (curvature_iff_sector_rank T).mp hc
  exact (quartic_rank B hs).trans (hB 4).le

end W9061591.MaxwellSectors

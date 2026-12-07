import WilsonLieAlgebra
namespace W9061591.WilsonLie
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open scoped ComplexConjugate BigOperators
private abbrev Mat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
private abbrev Flat (n : ℕ) := EuclideanSpace ℂ (Fin (n+1) × Fin (n+1))
private noncomputable def flatten (n : ℕ) : Mat n →ₗ[ℝ] Flat n where
  toFun X := WithLp.toLp 2 (fun p => X p.2 p.1)
  map_add' _ _ := by apply PiLp.ext; intro i; rfl
  map_smul' _ _ := by apply PiLp.ext; intro i; rfl
private theorem flat_inj (n : ℕ) : Function.Injective (flatten n) := by
  intro X Y h
  exact Matrix.ext fun i j => congrArg (fun w : Flat n => w (j,i)) h
private theorem trace_inner {g : GaugeGroup} {X : Mat g.n} (hx : X ∈ g.lieAlgebra)
    (Y : Mat g.n) : -(X*Y).trace.re = inner ℝ (flatten _ X) (flatten _ Y) := by
  calc
    _ = (star X * Y).trace.re := by rw [skew_of_mem hx,neg_mul,Matrix.trace_neg,Complex.neg_re]
    _ = _ := by
      simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Complex.re_sum,PiLp.inner_apply,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change (conj (X j i) * Y j i).re = inner ℝ (X j i) (Y j i)
      rw [Complex.inner,mul_comm]
theorem exists_color_equiv (g : GaugeGroup) :
    ∃ (m : ℕ) (e : Maxwell.Color m ≃ₗ[ℝ] g.lieAlgebra), ∀ c d : Maxwell.Color m,
      -((e c).val * (e d).val).trace.re = ((g.n+1 : ℕ) : ℝ) * inner ℝ c d := by
  classical
  let s := Real.sqrt ((g.n+1 : ℕ) : ℝ)
  have hdim : 0 < ((g.n+1 : ℕ) : ℝ) := by positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hdim
  let L : Mat g.n →ₗ[ℝ] Flat g.n := s⁻¹ • flatten g.n
  have li : Function.Injective L := by
    intro X Y h
    apply flat_inj
    have both := congrArg (fun z : Flat g.n => s • z) h
    change s • (s⁻¹ • flatten g.n X) = s • (s⁻¹ • flatten g.n Y) at both
    simpa only [smul_smul,mul_inv_cancel₀ hs.ne',one_smul] using both
  let S := g.lieAlgebra.map L
  let q : g.lieAlgebra ≃ₗ[ℝ] S := g.lieAlgebra.equivMapOfInjective L li
  let m := Module.finrank ℝ S
  let b : OrthonormalBasis (Fin m) ℝ S := stdOrthonormalBasis ℝ S
  let e : Maxwell.Color m ≃ₗ[ℝ] g.lieAlgebra := b.repr.symm.toLinearEquiv.trans q.symm
  refine ⟨m,e,?_⟩
  intro c d
  have coord (u : Maxwell.Color m) : L (e u).val = (b.repr.symm u).val := by
    change (q (q.symm (b.repr.symm u))).val = _
    rw [q.apply_symm_apply]
  have hh : inner ℝ c d = s⁻¹ * (s⁻¹ * inner ℝ (flatten g.n (e c).val) (flatten g.n (e d).val)) := by
    calc
      _ = inner ℝ (b.repr.symm c) (b.repr.symm d) := (b.repr.symm.inner_map_map c d).symm
      _ = inner ℝ (L (e c).val) (L (e d).val) := by rw [coord,coord]; rfl
      _ = _ := by
        change inner ℝ (s⁻¹ • flatten g.n (e c).val) (s⁻¹ • flatten g.n (e d).val) = _
        rw [real_inner_smul_left,real_inner_smul_right]
  rw [trace_inner (e c).property,hh]
  have scale : ((g.n+1 : ℕ) : ℝ) = s*s := (Real.mul_self_sqrt hdim.le).symm
  rw [scale]
  field_simp [hs.ne']
theorem exists_color_matrix (g : GaugeGroup) :
    ∃ (m : ℕ) (matrix : Maxwell.Color m →ₗ[ℝ] Mat g.n),
      LinearMap.range matrix = g.lieAlgebra ∧ ∀ c d : Maxwell.Color m,
        -(matrix c * matrix d).trace.re = ((g.n+1 : ℕ) : ℝ) * inner ℝ c d := by
  obtain ⟨m,e,form⟩ := exists_color_equiv g
  refine ⟨m,g.lieAlgebra.subtype.comp e.toLinearMap,?_,form⟩
  ext X
  constructor
  · rintro ⟨c,rfl⟩
    exact (e c).property
  · intro hx
    refine ⟨e.symm ⟨X,hx⟩,?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨X,hx⟩)
end W9061591.WilsonLie

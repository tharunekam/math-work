import WilsonHaar
namespace W9061591.MaxwellJets
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.Maxwell
open scoped BigOperators ContDiff
noncomputable section

theorem differentiable_diag {m j : ℕ} (A : Tensor m j) :
    Differentiable ℝ (diagonal A) := by
  exact (A.contDiff (n := ⊤)).differentiable (by simp) |>.comp (differentiable_pi.mpr fun _ => differentiable_id)

theorem pd_add {m j : ℕ} (a : Axis) (A B : Tensor m j) (x : Spacetime) :
    partialD a (diagonal (A + B)) x =
      partialD a (diagonal A) x + partialD a (diagonal B) x := by
  unfold partialD
  change fderiv ℝ (diagonal A + diagonal B) x _ = _
  rw [fderiv_add (differentiable_diag A x) (differentiable_diag B x)]
  rfl

theorem pd_smul {m j : ℕ} (a : Axis) (r : ℝ) (A : Tensor m j) (x : Spacetime) :
    partialD a (diagonal (r • A)) x = r • partialD a (diagonal A) x := by
  unfold partialD
  change fderiv ℝ (r • diagonal A) x _ = _
  rw [fderiv_const_smul (differentiable_diag A x)]
  rfl

/-- Closed and divergence-free symmetric antisymmetric-form jets form a real vector space. -/
noncomputable def shell (m j : ℕ) : Submodule ℝ (TwoJet m j) where
  carrier := { A | OnShell A }
  zero_mem' := by
    have hz : diagonal (0 : Tensor m j) = (fun _ => 0) := rfl
    refine ⟨by intros; rfl, by intros; simp, ?_, ?_⟩
    · intro a b c x
      simp [partialD, hz]
    · intro b x
      simp [partialD, hz]
  add_mem' := by
    intro A B hA hB
    obtain ⟨asym, aanti, aclosed, adiv⟩ := hA
    obtain ⟨bsym, banti, bclosed, bdiv⟩ := hB
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b v σ
      change A a b _ + B a b _ = A a b v + B a b v
      rw [asym a b v σ, bsym a b v σ]
    · intro a b
      change A a b + B a b = -(A b a + B b a)
      rw [aanti a b, banti a b, neg_add]
    · intro a b c x
      simp only [Pi.add_apply, pd_add]
      have h := congrArg₂ (· + ·) (aclosed a b c x) (bclosed a b c x)
      abel_nf at h ⊢
      exact h
    · intro b x
      simp only [Pi.add_apply, pd_add, Finset.sum_add_distrib, adiv b x, bdiv b x, zero_add]
  smul_mem' := by
    intro r A hA
    obtain ⟨sym, anti, closed, div⟩ := hA
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b v σ
      change r • A a b _ = r • A a b v
      rw [sym a b v σ]
    · intro a b
      change r • A a b = -(r • A b a)
      rw [anti a b, smul_neg]
    · intro a b c x
      simp only [Pi.smul_apply, pd_smul, ← smul_add, closed a b c x, smul_zero]
    · intro b x
      simp only [Pi.smul_apply, pd_smul, ← Finset.smul_sum, div b x, smul_zero]

theorem mem_shell {m j : ℕ} (A : TwoJet m j) : A ∈ shell m j ↔ OnShell A := Iff.rfl

private noncomputable def samples (m j : ℕ) :
    Tensor m j →ₗ[ℝ] ((Fin j → Axis) → Color m) where
  toFun A I := A (fun k => (EuclideanSpace.basisFun Axis ℝ) (I k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem samples_injective (m j : ℕ) : Function.Injective (samples m j) := by
  intro A B h
  have heq : A.toMultilinearMap = B.toMultilinearMap :=
    Module.Basis.ext_multilinear (fun _ : Fin j => (EuclideanSpace.basisFun Axis ℝ).toBasis)
      (fun v => congrFun h v)
  apply ContinuousMultilinearMap.ext
  intro v
  exact congrArg (fun a : MultilinearMap ℝ (fun _ : Fin j => Spacetime) (Color m) => a v) heq

instance finiteTensor (m j : ℕ) : FiniteDimensional ℝ (Tensor m j) :=
  FiniteDimensional.of_injective (samples m j) (samples_injective m j)

instance finiteShell (m j : ℕ) : FiniteDimensional ℝ (shell m j) :=
  FiniteDimensional.of_injective (shell m j).subtype Subtype.val_injective

noncomputable def shellBasis (m j : ℕ) :
    Module.Basis (Fin (Module.finrank ℝ (shell m j))) ℝ (shell m j) :=
  by
    classical
    letI : Module.Free ℝ (↥(shell m j)) := Module.Free.of_divisionRing (K := ℝ) (V := ↥(shell m j))
    exact Module.finBasis ℝ (↥(shell m j))

end
end W9061591.MaxwellJets

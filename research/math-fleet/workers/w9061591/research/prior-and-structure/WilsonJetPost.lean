import WilsonMaxwellShell
namespace W9061591.MaxwellJets
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Maxwell
open scoped BigOperators
noncomputable def jetPost {m n j : ℕ} (L : Color m →L[ℝ] Color n) : TwoJet m j →ₗ[ℝ] TwoJet n j where
  toFun A a b := L.compContinuousMultilinearMap (A a b)
  map_add' A B := by
    funext a b
    apply ContinuousMultilinearMap.ext
    intro v
    exact L.map_add (A a b v) (B a b v)
  map_smul' r A := by
    funext a b
    apply ContinuousMultilinearMap.ext
    intro v
    exact L.map_smul r (A a b v)
theorem jetPost_apply {m n j : ℕ} (L : Color m →L[ℝ] Color n) (A : TwoJet m j) (a b : Axis) :
    jetPost L A a b = L.compContinuousMultilinearMap (A a b) := rfl

theorem partial_post {m n j : ℕ} (L : Color m →L[ℝ] Color n) (A : Tensor m j) (a : Axis) (x : Spacetime) :
    partialD a (diagonal (L.compContinuousMultilinearMap A)) x = L (partialD a (diagonal A) x) := by
  have h : HasFDerivAt (fun y => L (diagonal A y)) (L.comp (fderiv ℝ (diagonal A) x)) x :=
    L.hasFDerivAt.comp x ((differentiable_diag A) x).hasFDerivAt
  exact congrArg (fun d : Spacetime →L[ℝ] Color n => d (EuclideanSpace.single a 1)) h.fderiv

theorem onShell_post {m n j : ℕ} (L : Color m →L[ℝ] Color n) {A : TwoJet m j} (h : OnShell A) :
    OnShell (jetPost L A) := by
  obtain ⟨sym,anti,closed,divfree⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · intro a b v σ
    exact congrArg L (sym a b v σ)
  · intro a b
    apply ContinuousMultilinearMap.ext
    intro v
    change L (A a b v) = -L (A b a v)
    rw [anti a b]
    exact L.map_neg _
  · intro a b c x
    have trans := congrArg L (closed a b c x)
    simp only [map_add,map_zero] at trans
    simpa only [jetPost_apply,partial_post] using trans
  · intro b x
    have trans := congrArg L (divfree b x)
    simp only [map_sum,map_zero] at trans
    simpa only [jetPost_apply,partial_post] using trans

noncomputable def shellPost {m n j : ℕ} (L : Color m →L[ℝ] Color n) : shell m j →ₗ[ℝ] shell n j where
  toFun A := ⟨jetPost L A.val,(mem_shell _).mpr (onShell_post L ((mem_shell _).mp A.property))⟩
  map_add' _ _ := Subtype.ext (map_add (jetPost L) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (jetPost L) _ _)
theorem shellPost_apply {m n j : ℕ} (L : Color m →L[ℝ] Color n) (A : shell m j) (a b : Axis) (v : Fin j → Spacetime) :
    (shellPost L A).val a b v = L (A.val a b v) := rfl
end W9061591.MaxwellJets

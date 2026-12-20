import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic

namespace CycleSubdivision

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The block matrix [A−bc,b;c,−1] as a linear map. -/
def augmented (A : V →ₗ[K] W) (b : K →ₗ[K] W) (c : V →ₗ[K] K) :
    V × K →ₗ[K] W × K :=
  let f := LinearMap.fst K V K
  let residual := LinearMap.snd K V K - c.comp f
  (A.comp f + b.comp residual).prod (-residual)

theorem augmented_zero (A : V →ₗ[K] W) (b : K →ₗ[K] W) (c : V →ₗ[K] K)
    (x : V) (t : K) :
    augmented A b c (x,t) = 0 ↔ A x = 0 ∧ t = c x := by
  change (A x + b (t - c x), -(t - c x)) = (0,0) ↔ _
  constructor
  · intro h
    have hp : -(t - c x) = 0 := congrArg Prod.snd h
    have ht : t = c x := sub_eq_zero.mp (neg_eq_zero.mp hp)
    have ha : A x + b (t - c x) = 0 := congrArg Prod.fst h
    exact ⟨by simpa [ht] using ha, ht⟩
  · rintro ⟨ha, rfl⟩
    simp [ha]

def kernelEquiv (A : V →ₗ[K] W) (b : K →ₗ[K] W) (c : V →ₗ[K] K) :
    LinearMap.ker A ≃ₗ[K] LinearMap.ker (augmented A b c) where
  toFun x := ⟨(x.val, c x.val),
    (augmented_zero A b c x.val (c x.val)).mpr ⟨x.property, rfl⟩⟩
  invFun y := ⟨y.val.1, ((augmented_zero A b c y.val.1 y.val.2).mp y.property).1⟩
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact ((augmented_zero A b c y.val.1 y.val.2).mp y.property).2.symm
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact c.map_add _ _
  map_smul' a x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact c.map_smul _ _

theorem rank_augmented [FiniteDimensional K V] (A : V →ₗ[K] W)
    (b : K →ₗ[K] W) (c : V →ₗ[K] K) :
    Module.finrank K (LinearMap.range (augmented A b c)) =
      Module.finrank K (LinearMap.range A) + 1 := by
  have before := LinearMap.finrank_range_add_finrank_ker A
  have after := LinearMap.finrank_range_add_finrank_ker (augmented A b c)
  have hk := (kernelEquiv A b c).finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at after
  omega

end CycleSubdivision

#print axioms CycleSubdivision.augmented_zero
#print axioms CycleSubdivision.kernelEquiv
#print axioms CycleSubdivision.rank_augmented

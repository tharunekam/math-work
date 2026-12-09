import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Erdos77DiagonalExtension

open Matrix Module Submodule
open scoped BigOperators

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- Zero diagonal with every other entry one. -/
def hollow : Matrix ι ι F := Matrix.of (fun _ _ => (1 : F)) - (1 : Matrix ι ι F)

theorem hollow_act (x : ι → F) (i : ι) :
    (hollow.mulVecLin x) i = (∑ j, x j) - x i := by
  rw [Matrix.mulVecLin_apply, hollow, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp [Matrix.mulVec, dotProduct]

private theorem kernel_coordinates (x : LinearMap.ker (hollow (F := F) (ι := ι)).mulVecLin)
    (i : ι) : x.val i = ∑ j, x.val j := by
  have hx : (hollow.mulVecLin x.val) i = 0 := congrFun x.property i
  rw [hollow_act] at hx
  exact (sub_eq_zero.mp hx).symm

/-- The kernel of the hollow all-ones matrix embeds linearly into the field. -/
theorem hollow_rank_add_one :
    Fintype.card ι ≤ (hollow (F := F) (ι := ι)).rank + 1 := by
  let A := hollow (F := F) (ι := ι)
  let summ : (ι → F) →ₗ[F] F := ∑ i : ι, LinearMap.proj i
  let φ := summ.comp (LinearMap.ker A.mulVecLin).subtype
  have injective : Function.Injective φ := by
    intro x y heq
    have sums : ∑ i, x.val i = ∑ i, y.val i := by
      simpa [φ, summ] using heq
    apply Subtype.ext
    funext i
    exact (kernel_coordinates x i).trans (sums.trans (kernel_coordinates y i).symm)
  have dim := LinearMap.finrank_le_finrank_of_injective injective
  have small : Module.finrank F (LinearMap.ker A.mulVecLin) ≤ 1 := by simpa using dim
  have total := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at total
  change Fintype.card ι ≤ Module.finrank F (LinearMap.range A.mulVecLin) + 1
  omega

/-- If the cardinality does not map to one, the hollow block is nonsingular. -/
theorem hollow_rank_full (nonexceptional : (Fintype.card ι : F) - 1 ≠ 0) :
    (hollow (F := F) (ι := ι)).rank = Fintype.card ι := by
  let A := hollow (F := F) (ι := ι)
  have kerzero : LinearMap.ker A.mulVecLin = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let y : LinearMap.ker A.mulVecLin := ⟨x,hx⟩
    have each (i : ι) : x i = ∑ j, x j := kernel_coordinates y i
    have eqsum : ∑ j, x j = (Fintype.card ι : F) * (∑ j, x j) := calc
      _ = ∑ _i : ι, (∑ j, x j) := Finset.sum_congr rfl (fun i _ => each i)
      _ = _ := by simp
    have annih : ((Fintype.card ι : F) - 1) * (∑ j, x j) = 0 := by
      rw [sub_mul, one_mul, ← eqsum, sub_self]
    have zero := (mul_eq_zero.mp annih).resolve_left nonexceptional
    funext i
    exact (each i).trans zero
  have total := A.mulVecLin.finrank_range_add_finrank_ker
  rw [kerzero] at total
  change Module.finrank F (LinearMap.range A.mulVecLin) = Fintype.card ι
  simpa using total

end Erdos77DiagonalExtension

#print axioms Erdos77DiagonalExtension.hollow_rank_add_one
#print axioms Erdos77DiagonalExtension.hollow_rank_full

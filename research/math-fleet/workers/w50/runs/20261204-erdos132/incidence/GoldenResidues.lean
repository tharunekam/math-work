import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith

namespace Erdos132.GoldenResidues

open scoped QuadraticAlgebra

abbrev O := QuadraticAlgebra ℤ 1 1
abbrev F := QuadraticAlgebra (ZMod 2) 1 1

local instance irreducible : Fact (∀ r : ZMod 2, r^2 ≠ 1 + 1*r) := ⟨by decide⟩

instance residueField : Field F := inferInstanceAs (Field (QuadraticAlgebra (ZMod 2) 1 1))
instance residueChar : CharP F 2 :=
  charP_of_injective_algebraMap (QuadraticAlgebra.algebraMap_injective (a := (1 : ZMod 2)) (b := 1)) 2

/-- The four residue digits are ordered solely to orient the pairs at each
fixed nonzero displacement. -/
def residueCode (x : F) : Nat := 2*x.re.val+x.im.val

private theorem code_injective : Function.Injective residueCode := by
  intro x y h
  change 2*x.re.val+x.im.val = 2*y.re.val+y.im.val at h
  have hx := x.im.val_lt
  have hy := y.im.val_lt
  apply QuadraticAlgebra.ext
  · apply ZMod.val_injective 2
    omega
  · apply ZMod.val_injective 2
    omega

noncomputable instance residueOrder : LinearOrder F := LinearOrder.lift' residueCode code_injective

/-- Evaluation at the real golden ratio makes the quadratic order into a
subring of the real numbers. -/
noncomputable def real : O →+* ℝ :=
  (QuadraticAlgebra.lift ⟨Real.goldenRatio, by
    calc
      Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 :=
        (pow_two _).symm.trans Real.goldenRatio_sq
      _ = _ := by simp [add_comm]⟩).toRingHom

theorem real_apply (z : O) : real z = (z.re : ℝ) + (z.im : ℝ)*Real.goldenRatio := by
  change z.re • (1:ℝ) + z.im • Real.goldenRatio = _
  simp [zsmul_eq_mul]

theorem real_injective : Function.Injective real := by
  intro z w h
  rw [real_apply, real_apply] at h
  by_cases eq : z.im = w.im
  · apply QuadraticAlgebra.ext
    · rw [eq] at h
      exact_mod_cast add_right_cancel h
    · exact eq
  · exfalso
    have nonzero : z.im-w.im ≠ 0 := sub_ne_zero.mpr eq
    apply (irrational_iff_ne_rational _).mp Real.goldenRatio_irrational
      (w.re-z.re) (z.im-w.im) nonzero
    apply (eq_div_iff (by exact_mod_cast nonzero)).mpr
    push_cast
    linarith

instance orderDomain : IsDomain O :=
  { real_injective.isLeftCancelMulZero real (map_zero real) (map_mul real),
    real_injective.isRightCancelMulZero real (map_zero real) (map_mul real) with
    exists_pair_ne := ⟨0,1,zero_ne_one⟩ }

/-- Reduce the two integer coefficients independently modulo two. -/
def reduce : O →+* F where
  toFun z := ⟨z.re, z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp

theorem surjective : Function.Surjective reduce := by
  intro z
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective z.re
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective z.im
  exact ⟨⟨a,b⟩, QuadraticAlgebra.ext ha hb⟩

theorem kernel_two (z : O) (h : reduce z = 0) : ∃ c, z=2*c := by
  have re0 : (z.re : ZMod 2) = 0 := congrArg QuadraticAlgebra.re h
  have im0 : (z.im : ZMod 2) = 0 := congrArg QuadraticAlgebra.im h
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re 2).mp re0
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im 2).mp im0
  refine ⟨⟨a,b⟩, ?_⟩
  apply QuadraticAlgebra.ext
  · simpa using ha
  · simpa using hb

private theorem separated_int (a : ℤ) (all : ∀ k : Nat, (2:ℤ)^k ∣ a) : a=0 := by
  by_contra ne
  obtain ⟨b,hb⟩ := all a.natAbs
  have d := congrArg Int.natAbs hb
  rw [Int.natAbs_mul, Int.natAbs_pow] at d
  change a.natAbs = 2^a.natAbs*b.natAbs at d
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (show 2^a.natAbs ∣ a.natAbs from ⟨_,d⟩)
  exact (Nat.not_le_of_lt (Nat.lt_two_pow_self (n := a.natAbs))) le

theorem separated (z : O) (all : ∀ k : Nat, (2:O)^k ∣ z) : z=0 := by
  have both (k : Nat) : (2:ℤ)^k ∣ z.re ∧ (2:ℤ)^k ∣ z.im := by
    apply QuadraticAlgebra.algebraMap_dvd_iff.mp
    simpa using all k
  exact QuadraticAlgebra.ext (separated_int z.re (fun k => (both k).1))
    (separated_int z.im (fun k => (both k).2))

end Erdos132.GoldenResidues

#print axioms Erdos132.GoldenResidues.real_injective
#print axioms Erdos132.GoldenResidues.surjective
#print axioms Erdos132.GoldenResidues.kernel_two
#print axioms Erdos132.GoldenResidues.separated

import CoreVariableStepPlanarBijection
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

namespace E138Regularity.PhysicalProbeSampling

/-- A genuine nonzero field stride supplies the exact natural modular
inverse certificate required by the checked original-site permutation. -/
theorem original_prime_inverse_certificate {p : ℕ} [Fact p.Prime] (q : ZMod p) (qn : q≠0) :
    q.val*(q⁻¹).val%p=1 := by
  rw [←ZMod.val_mul,mul_inv_cancel₀ qn,ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]

/-- Natural finite indices convert back to their original field point,
including after multiplication by the cell's chosen physical stride. -/
theorem original_cyclic_mul_is_field_mul {p : ℕ} [Fact p.Prime] (q : ZMod p) (t : Fin p) :
    ((originalCyclicMul (Fact.out : p.Prime).pos q.val t).val:ZMod p)=q*(t.val:ZMod p) := by
  apply ZMod.val_injective p
  rw [ZMod.val_natCast_of_lt (originalCyclicMul (Fact.out : p.Prime).pos q.val t).isLt,
    ZMod.val_mul,ZMod.val_natCast_of_lt t.isLt]
  rfl

theorem original_prime_planar_permutations {H p : ℕ} [Fact p.Prime]
    (P : CorePhysicalGrid H) (V : CorePhysicalGrid p) (q : P.Cell → ZMod p) (nz : ∀ c, q c≠0) :
    let R := (c : P.Cell) × Fin (P.length c)
    let Z := (v : V.Cell) × Fin (V.length v)
    Function.Bijective (fun z : R × Z => (P.put z.1,q z.1.1*((V.put z.2).val:ZMod p))) := by
  intro R Z
  let pp := (Fact.out : p.Prime).pos
  let act (z : R × Z) := (P.put z.1,originalCyclicMul pp (q z.1.1).val (V.put z.2))
  let back (w : Fin H × Fin p) :=
    (P.get w.1,V.get (originalCyclicMul pp ((q (P.get w.1).1)⁻¹).val w.2))
  obtain ⟨left,right⟩ := core_variable_step_planar_bijection P V pp (fun c => (q c).val)
    (fun c => ((q c)⁻¹).val) (fun c => original_prime_inverse_certificate _ (nz c))
  let height : Fin p ≃ ZMod p :=
    { toFun := fun t => (t.val:ZMod p), invFun := fun y => ⟨y.val,y.val_lt⟩,
      left_inv := fun t => Fin.ext (ZMod.val_natCast_of_lt t.isLt), right_inv := ZMod.natCast_zmod_val }
  have bij : Function.Bijective act :=
    ⟨(show Function.LeftInverse back act from left).injective,
     (show Function.RightInverse back act from right).surjective⟩
  let lift := Equiv.prodCongr (Equiv.refl (Fin H)) height
  have same (z : R × Z) : lift (act z)=(P.put z.1,q z.1.1*((V.put z.2).val:ZMod p)) := by
    exact Prod.ext rfl (original_cyclic_mul_is_field_mul _ _)
  exact (funext same) ▸ lift.bijective.comp bij

end E138Regularity.PhysicalProbeSampling

module
prelude
public import Init.Data.Nat.Lemmas

public section

namespace E138Regularity.PhysicalProbeSampling

/-- Congruence recovers the unique original residue and then cancellation
recovers the position on that residue chain. -/
theorem core_residue_coordinates {q e d x y : Nat} (qp : 0<q) (er : e<q) (dr : d<q)
    (same : e+q*x=d+q*y) : e=d ∧ x=y := by
  have read (v k : Nat) (small : v<q) : (v+q*k)%q=v := by
    rw [Nat.add_comm v,Nat.mul_add_mod,Nat.mod_eq_of_lt small]
  have h : e=d := (read e x er).symm.trans ((congrArg (fun z => z%q) same).trans (read d y dr))
  refine ⟨h,?_⟩
  rw [h] at same
  exact Nat.eq_of_mul_eq_mul_left qp (Nat.add_left_cancel same)

end E138Regularity.PhysicalProbeSampling

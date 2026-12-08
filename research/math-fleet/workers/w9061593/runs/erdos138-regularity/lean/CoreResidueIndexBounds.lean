module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Omega
public import Init.RCases

public section

namespace E138Regularity.PhysicalProbeSampling

theorem core_index_in_chain {N q e k : Nat} (qp : 0<q) (er : e<q) :
    e+q*k<N ↔ k<N/q+(if e<N%q then 1 else 0) := by
  have de := Nat.div_add_mod N q
  have rem := Nat.mod_lt N qp
  rcases Nat.lt_trichotomy k (N/q) with low|same|high
  · have bound := Nat.mul_le_mul_left q low
    rw [Nat.mul_succ] at bound
    split <;> omega
  · subst k
    split <;> omega
  · have bound := Nat.mul_le_mul_left q high
    rw [Nat.mul_succ] at bound
    split <;> omega

end E138Regularity.PhysicalProbeSampling

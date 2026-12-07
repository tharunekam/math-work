module
prelude
public import RamseyAlterationFinite
public import Init.Omega
public import Init.Data.AC

@[expose] public section

namespace Erdos77RamseyEntropy

/-- No starting population can certify eight remaining vertices using
the unmodified first-moment alteration for four-cliques. Thus the uniform
offset 3 in the finite criterion cannot be reduced to 2 by changing n. -/
theorem alteration_cannot_certify_eight (n : Nat) (lower : 8≤n) :
    (n-8)*2^(binomialViaFalling 4 2)<2*binomialViaFalling n 4 := by
  by_cases small : n<12
  · have finite : ∀ a : Fin 12,8≤a.val →
        (a.val-8)*2^(binomialViaFalling 4 2)<2*binomialViaFalling a.val 4 := by decide +kernel
    exact finite ⟨n,small⟩ lower
  have factors : 10*(11*12)≤(n-2)*((n-1)*n) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have numer : (55*(n-3))*24≤falling n 4 := calc
    _ = (n-3)*(10*(11*12)) := by
      rw [show 10*(11*12)=55*24 by decide]
      ac_rfl
    _ ≤ (n-3)*((n-2)*((n-1)*n)) := Nat.mul_le_mul_left _ factors
    _ = _ := by simp only [falling,Nat.sub_zero,Nat.mul_one]
  have quotient : 55*(n-3)≤binomialViaFalling n 4 := by
    change 55*(n-3)≤falling n 4/24
    exact (Nat.le_div_iff_mul_le (by decide : 0<24)).mpr numer
  have edges : 2^(binomialViaFalling 4 2)=64 := by decide +kernel
  rw [edges]
  omega

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.alteration_cannot_certify_eight

module

prelude
public import RoughWitnessCutoff
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

theorem prime_of_rough_below_square {n B : Nat} (rough : HasRough53 n B) (small : n < 53*53) :
    ∃ h, AllowedIn n B h ∧ 53 ≤ n-h ∧ HasOnlyTrivialDivisors (n-h) := by
  obtain ⟨h,a,lower⟩ := rough
  have size := a.2.2.1
  have upper := (leastDivisor_spec (show 1<n-h by omega)).2 (n-h) (by omega) (Nat.dvd_refl _)
  refine ⟨h,a,by omega,?_⟩
  apply Classical.byContradiction
  intro comp
  have sq := leastDivisor_sq_le (show 1<n-h by omega) comp
  have both := Nat.mul_le_mul lower lower
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at sq
  omega

/-- The finite prime-witness interval has no global avoidance assumption. -/
theorem prime_witness_55_through_1157 (n : Nat) (lo : 55 ≤ n) (hi : n ≤ 1157) :
    ∃ h, AllowedIn n 142132 h ∧ 53 ≤ n-h ∧ HasOnlyTrivialDivisors (n-h) := by
  apply prime_of_rough_below_square (small := by omega)
  rcases Classical.em (n < 103) with h55 | h55
  · exact RoughWitness55.covered n (by omega) h55
  rcases Classical.em (n < 151) with h103 | h103
  · exact RoughWitness103.covered n (by omega) h103
  rcases Classical.em (n < 199) with h151 | h151
  · exact RoughWitness151.covered n (by omega) h151
  rcases Classical.em (n < 247) with h199 | h199
  · exact RoughWitness199.covered n (by omega) h199
  rcases Classical.em (n < 295) with h247 | h247
  · exact RoughWitness247.covered n (by omega) h247
  rcases Classical.em (n < 343) with h295 | h295
  · exact RoughWitness295.covered n (by omega) h295
  rcases Classical.em (n < 391) with h343 | h343
  · exact RoughWitness343.covered n (by omega) h343
  rcases Classical.em (n < 439) with h391 | h391
  · exact RoughWitness391.covered n (by omega) h391
  rcases Classical.em (n < 487) with h439 | h439
  · exact RoughWitness439.covered n (by omega) h439
  rcases Classical.em (n < 535) with h487 | h487
  · exact RoughWitness487.covered n (by omega) h487
  rcases Classical.em (n < 583) with h535 | h535
  · exact RoughWitness535.covered n (by omega) h535
  rcases Classical.em (n < 631) with h583 | h583
  · exact RoughWitness583.covered n (by omega) h583
  rcases Classical.em (n < 679) with h631 | h631
  · exact RoughWitness631.covered n (by omega) h631
  rcases Classical.em (n < 727) with h679 | h679
  · exact RoughWitness679.covered n (by omega) h679
  rcases Classical.em (n < 775) with h727 | h727
  · exact RoughWitness727.covered n (by omega) h727
  rcases Classical.em (n < 823) with h775 | h775
  · exact RoughWitness775.covered n (by omega) h775
  rcases Classical.em (n < 871) with h823 | h823
  · exact RoughWitness823.covered n (by omega) h823
  rcases Classical.em (n < 919) with h871 | h871
  · exact RoughWitness871.covered n (by omega) h871
  rcases Classical.em (n < 967) with h919 | h919
  · exact RoughWitness919.covered n (by omega) h919
  rcases Classical.em (n < 1015) with h967 | h967
  · exact RoughWitness967.covered n (by omega) h967
  rcases Classical.em (n < 1063) with h1015 | h1015
  · exact RoughWitness1015.covered n (by omega) h1015
  rcases Classical.em (n < 1111) with h1063 | h1063
  · exact RoughWitness1063.covered n (by omega) h1063
  rcases Classical.em (n < 1158) with h1111 | h1111
  · exact RoughWitness1111.covered n (by omega) h1111
  omega

#print axioms prime_witness_55_through_1157
end A154258.ResidueCertificate.Core

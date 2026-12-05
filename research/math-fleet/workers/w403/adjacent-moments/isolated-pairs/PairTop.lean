import DyadicDecoder

namespace AdjacentMoments

/-- Every nonconstant contribution to row m is divisible by m. -/
theorem row_congruence (bs : List Bool) (q : State) (k m : Nat)
    (hq : ∃ b,q m=m*b+1) : ∃ b,applyBits q k bs m=m*b+1 := by
  induction bs generalizing k q with
  | nil => exact hq
  | cons bit bs ih =>
    cases bit with
    | false => exact ih q (k+1) hq
    | true =>
      obtain ⟨b,hb⟩ := hq
      apply ih (insertWeight q k) (k+1) ⟨b+2^k*q (m+1),?_⟩
      simp only [insertWeight,hb];grind

theorem powers_two_residue_three (e : Nat) :
    (∃ z,2^e=3*z+1) ∨ (∃ z,2^e=3*z+2) := by
  induction e with
  | zero => exact Or.inl ⟨0,rfl⟩
  | succ e ih =>
    rcases ih with ⟨z,hz⟩|⟨z,hz⟩
    · exact Or.inr ⟨2*z,by rw [Nat.pow_succ,hz];omega⟩
    · exact Or.inl ⟨2*z+1,by rw [Nat.pow_succ,hz];omega⟩

/-- The leading coefficients for two ordinary and two exceptional moving
    weights can never be equal, whatever the stationary supports or offsets. -/
theorem moving_pair_top_ne (P T : List Bool) (a b c d : Nat) :
    2*2^(a+b)*applyBits (fun _=>1) 1 P 3 ≠
    12*2^(c+d)*applyBits (fun _=>1) 1 T 5 := by
  obtain ⟨u,hu⟩ := row_congruence P (fun _=>1) 1 3 ⟨0,rfl⟩
  let right := 4*2^(c+d)*applyBits (fun _=>1) 1 T 5
  have hr : 12*2^(c+d)*applyBits (fun _=>1) 1 T 5=3*right := by dsimp [right];grind
  have hp : 2*2^(a+b)=2^(a+b+1) := by rw [Nat.pow_succ,Nat.mul_comm]
  rw [hp,hu,hr]
  rcases powers_two_residue_three (a+b+1) with ⟨z,hz⟩|⟨z,hz⟩
  · rw [hz]
    have h : (3*z+1)*(3*u+1)=3*((3*z+1)*u+z)+1 := by grind
    omega
  · rw [hz]
    have h : (3*z+2)*(3*u+1)=3*((3*z+2)*u+z)+2 := by grind
    omega

#print axioms row_congruence
#print axioms moving_pair_top_ne
end AdjacentMoments

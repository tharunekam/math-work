import lemmas.PrimitiveOrderStep
import lemmas.PrimitiveDepthAssembly

namespace PrimitiveSelector

private def fifthSum (b : Nat) : Nat := (((b+1)*b+1)*b+1)*b+1

private theorem fifth_factor (h : Nat) : (1+h)^5 = 1+h*fifthSum (1+h) := by
  let b := 1+h
  have step (t g : Nat) (key : b^t = 1+h*g) : b^(t+1) = 1+h*(g*b+1) := by
    rw [Nat.pow_succ, key, Nat.add_mul, Nat.one_mul, Nat.mul_add h, Nat.mul_one]
    dsimp [b]
    ac_rfl
  have one : b^1 = 1+h*1 := by simp [b]
  have two := step 1 1 one
  have three := step 2 _ two
  have four := step 3 _ three
  simpa only [fifthSum, Nat.one_mul] using step 4 _ four

private theorem fifth_residue {b : Nat} (hb : b%5=1) : fifthSum b % 25 = 5 := by
  have plus {a a' z z' : Nat} (h : a%25=a'%25) (g : z%25=z'%25) :
      (a+z)%25=(a'+z')%25 := by rw [Nat.add_mod a, Nat.add_mod a', h, g]
  have mult {a a' z z' : Nat} (h : a%25=a'%25) (g : z%25=z'%25) :
      (a*z)%25=(a'*z')%25 := by rw [Nat.mul_mod a, Nat.mul_mod a', h, g]
  have hb' : b%25 = (b%25)%25 := (Nat.mod_mod b 25).symm
  have reduce : fifthSum b % 25 = fifthSum (b%25) % 25 := by
    unfold fifthSum
    repeat first | rfl | exact hb' | apply plus | apply mult
  have table : ∀ z : Fin 25, z.val%5=1 → fifthSum z.val % 25=5 := by decide
  apply reduce.trans (table ⟨b%25,Nat.mod_lt _ (by decide)⟩ ?_)
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25)] using hb

/-- The first nonzero 5-adic digit of 9^(2·5^s)-1 is one. -/
theorem nineFivePower (s : Nat) :
    ∃ u : Nat, u%5=1 ∧ 9^(2*5^s)=1+5^(s+1)*u := by
  induction s with
  | zero => exact ⟨16, by decide, by decide⟩
  | succ s ih =>
    obtain ⟨u,hu,base⟩ := ih
    let b := 1+5^(s+1)*u
    have hb : b%5=1 := by
      change (1+5^(s+1)*u)%5=1
      have rearrange : 5^(s+1)*u=5*(5^s*u) := by rw [Nat.pow_succ]; ac_rfl
      rw [rearrange,Nat.add_mul_mod_self_left]
    have res := fifth_residue hb
    let w := fifthSum b / 25
    have split : fifthSum b = 5*(1+5*w) := by
      have := Nat.div_add_mod (fifthSum b) 25
      dsimp [w]
      omega
    refine ⟨u*(1+5*w), ?_, ?_⟩
    · rw [Nat.mul_mod,hu,Nat.add_mul_mod_self_left]
      decide
    · calc
        9^(2*5^(s+1)) = (9^(2*5^s))^5 := by
          rw [← Nat.pow_mul, Nat.pow_succ 5 s, Nat.mul_assoc]
        _ = (1+5^(s+1)*u)^5 := by rw [base]
        _ = 1+(5^(s+1)*u)*fifthSum b := fifth_factor _
        _ = 1+5^((s+1)+1)*(u*(1+5*w)) := by
          rw [split,Nat.pow_succ 5 (s+1)]
          ac_rfl

private theorem order_divides_exponent (s b : Nat) (hit : 5^(s+1) ∣ 9^b-1) :
    2*5^s ∣ b := by
  induction s with
  | zero =>
    change 5 ∣ 9^b-1 at hit
    obtain ⟨w,hw⟩ := hit
    have pos : 0 < 9^b := Nat.pow_pos (by decide)
    have eq : 9^b = 1+5*w := by omega
    have ret : 9^b%5=1 := by rw [eq,Nat.add_mul_mod_self_left]
    have even : b%2=0 := by
      by_cases hz : b%2=0
      · exact hz
      · have odd : b=2*(b/2)+1 := by omega
        have evenPow : 9^(2*(b/2))%5=1 := by
          rw [Nat.pow_mul, Nat.pow_mod (9^2), show 9^2%5=1 by decide, Nat.one_pow]
        rw [odd,Nat.pow_succ,Nat.mul_mod,evenPow] at ret
        contradiction
    simpa using Nat.dvd_of_mod_eq_zero even
  | succ s ih =>
    have nested : 5^(s+1) ∣ 5^((s+1)+1) := by
      rw [Nat.pow_succ 5 (s+1)]
      exact Nat.dvd_mul_right _ _
    obtain ⟨t,ht⟩ := ih (Nat.dvd_trans nested hit)
    obtain ⟨u,hu,base⟩ := nineFivePower s
    have unit : 5.gcd u=1 := by rw [Nat.gcd_rec 5 u,hu]; decide
    have divides : 5 ∣ t := by
      apply Decidable.byContradiction
      intro miss
      have excl := (exactPowerStep (q:=5) (s:=s+1) (by decide) (by omega) unit miss).2
      apply excl
      simpa only [ht, Nat.pow_mul, base] using hit
    obtain ⟨v,hv⟩ := divides
    exact ⟨v, by rw [ht,hv,Nat.pow_succ 5 s]; ac_rfl⟩

/-- The full return period of 9 modulo 25^k for positive k. -/
theorem nineReturnIff {k b : Nat} (hk : 0 < k) :
    9^b % 25^k = 1 ↔ selectorPeriod k ∣ b := by
  let s := 2*k-1
  have sexp : s+1=2*k := by dsimp [s]; omega
  have modEq : 5^(s+1)=25^k := by rw [sexp,Nat.pow_mul]
  have size : 1 < 25^k := by
    have h := Nat.pow_le_pow_right (n:=25) (by decide : 0 < 25) (show 1 ≤ k from hk)
    omega
  have basis : 9^(selectorPeriod k)%25^k = 1 := by
    obtain ⟨u,_,val⟩ := nineFivePower s
    change 9^(2*5^s)%25^k=1
    rw [val,modEq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt size]
  constructor
  · intro hit
    have pos : 0 < 9^b := Nat.pow_pos (by decide)
    have split := Nat.div_add_mod (9^b) (25^k)
    have dv : 5^(s+1) ∣ 9^b-1 := ⟨9^b/25^k, by rw [modEq]; omega⟩
    exact order_divides_exponent s b dv
  · rintro ⟨j,rfl⟩
    rw [Nat.pow_mul,Nat.pow_mod,basis,Nat.one_pow,Nat.mod_eq_of_lt size]

/-- The digit used by both selector constructions selects exactly b=0 in
the canonical range of exponents. -/
theorem selectorExponentZero {k n b : Nat} (hk : 0 < k) (hn : 0 < n)
    (digit : (n-1)%5^(2*k+1)=25^k) (range : b < selectorPeriod k) :
    9^b % 25^k = n % 25^k ↔ b = 0 := by
  have modEq : 5^(2*k)=25^k := by rw [Nat.pow_mul]
  have div := (exact_five_order digit).1
  rw [modEq] at div
  obtain ⟨j,hj⟩ := div
  have size : 1 < 25^k := by
    have h := Nat.pow_le_pow_right (n:=25) (by decide : 0 < 25) (show 1 ≤ k from hk)
    omega
  have form : n=1+25^k*j := by omega
  rw [form,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt size,nineReturnIff hk]
  constructor
  · intro divides
    by_cases zero : b=0
    · exact zero
    · have := Nat.le_of_dvd (by omega : 0 < b) divides
      omega
  · intro zero
    rw [zero]
    exact Nat.dvd_zero _

end PrimitiveSelector

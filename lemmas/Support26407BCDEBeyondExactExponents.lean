prelude
import Support26407BCDEBeyondExactBinary

namespace Support26407BCDEBeyondExactExponents
open Repeated41TailRows Repeated41TailEulerOvershoot Support26407PredecessorForcing

private theorem coprime_product (V : List Nat)
    (ordinary : ∀ q ∈ V, PrimeDivisors q ∧ q ≠ 41) : Nat.Coprime 41 V.prod := by
  induction V with
  | nil => decide
  | cons q qs ih =>
    have prime : PrimeDivisors 41 := trialPrime_sound (by decide +kernel)
    have ⟨hq,ne⟩ := ordinary q (by simp)
    have c : Nat.Coprime 41 q := by
      rcases prime.2 _ (Nat.gcd_dvd_left 41 q) with one | is41
      · exact one
      · have eq := Nat.gcd_dvd_right 41 q
        rw [is41] at eq
        rcases hq.2 41 eq with one | ex
        · omega
        · exact (ne ex.symm).elim
    exact c.mul_right (ih (fun p hp => ordinary p (List.mem_cons_of_mem _ hp)))

/-- In the physical Euler balance the 41-adic exponent of the binary
successor times the ordinary numerator is exactly the other exceptional exponent. -/
theorem exact_41 {V : List Nat} {a b seed : Nat} (h : Support V (2^a) (41^b) seed) :
    41^b ∣ (2^a+1)*numerator V ∧ ¬ 41^(b+1) ∣ (2^a+1)*numerator V := by
  have bal : (41^b+1)*((2^a+1)*numerator V) = 41^b*((2*2^a)*V.prod) := by
    calc
      _ = (2^a+1)*(41^b+1)*numerator V := by ac_rfl
      _ = 2*2^a*41^b*V.prod := h.balance
      _ = _ := by ac_rfl
  have cop : Nat.Coprime (41^b) (41^b+1) := by simp [Nat.Coprime]
  refine ⟨cop.dvd_of_dvd_mul_left (bal ▸ Nat.dvd_mul_right _ _), ?_⟩
  intro high
  have more : 41^(b+1) ∣ 41^b*((2*2^a)*V.prod) := by
    rw [← bal]
    exact Nat.dvd_trans high (Nat.dvd_mul_left _ _)
  rw [Nat.pow_succ] at more
  have bad := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0<41)) more
  have c2 : Nat.Coprime 41 2 := by decide
  have free := (c2.mul_right (c2.pow_right a)).mul_right
    (coprime_product V (fun q hq => ⟨(h.ordinary q hq).1,(h.ordinary q hq).2.2⟩))
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<41) (Nat.dvd_refl 41) bad free

/-- A fixed natural number cannot have two different exact p-adic orders. -/
theorem order_unique {p x i j : Nat} (hi : p^i ∣ x ∧ ¬p^(i+1) ∣ x)
    (hj : p^j ∣ x ∧ ¬p^(j+1) ∣ x) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact (hi.2 (Nat.dvd_trans (Nat.pow_dvd_pow p lt) hj.1)).elim
  · exact eq
  · exact (hj.2 (Nat.dvd_trans (Nat.pow_dvd_pow p gt) hi.1)).elim

/-- The ordinary numerator alone determines both exceptional exponents,
even if two supports have different prime lists or distinct binary seeds. -/
theorem exponents_of_equal_numerator {V W : List Nat} {a b c d s t : Nat}
    (h : Support V (2^a) (41^b) s) (k : Support W (2^c) (41^d) t)
    (eq : numerator V = numerator W) : a=c ∧ b=d := by
  have aeq := order_unique (Support26407BCDEBeyondExactBinary.exact_binary h)
    (eq ▸ Support26407BCDEBeyondExactBinary.exact_binary k)
  subst c
  exact ⟨rfl, order_unique (exact_41 h) (eq ▸ exact_41 k)⟩

#print axioms exact_41
#print axioms exponents_of_equal_numerator
end Support26407BCDEBeyondExactExponents

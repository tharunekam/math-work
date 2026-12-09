prelude
import Support26407PredecessorForcing

namespace Support26407BCDEBeyondExactBinary
open Repeated41TailRows Repeated41TailEulerOvershoot Support26407PredecessorForcing

private theorem odd_prod (V : List Nat) (ordinary : ∀ p∈V, PrimeDivisors p ∧ p≠2) :
    V.prod % 2 = 1 := by
  induction V with
  | nil => decide
  | cons p ps ih =>
    have h := ordinary p (by simp)
    have odd : p%2=1 := by
      by_cases zero : p%2=0
      · rcases h.1.2 2 (Nat.dvd_iff_mod_eq_zero.mpr zero) with he | he
        · omega
        · exact (h.2 he.symm).elim
      · omega
    have rest := ih (fun q hq => ordinary q (List.mem_cons_of_mem _ hq))
    change (p*ps.prod)%2 = 1
    rw [Nat.mul_mod, odd, rest]

private theorem coprime_of_odd {n : Nat} (odd : n%2=1) : Nat.Coprime 2 n := by
  have prime : PrimeDivisors 2 := trialPrime_sound (by decide +kernel)
  rcases prime.2 _ (Nat.gcd_dvd_left 2 n) with h|h
  · exact h
  · have hd := Nat.gcd_dvd_right 2 n
    rw [h, Nat.dvd_iff_mod_eq_zero] at hd
    omega

/-- In the physical support equation the ordinary successor product has
exactly the binary exceptional exponent as its 2-adic valuation. -/
theorem exact_binary {V : List Nat} {a b seed : Nat} (h : Support V (2^a) (41^b) seed) :
    2^a ∣ numerator V ∧ ¬ 2^(a+1) ∣ numerator V := by
  have apos : 0<a := by
    by_cases ha : a=0
    · have hf := h.binaryFloor
      rw [ha, Nat.pow_zero] at hf
      exact False.elim ((by decide +kernel : ¬ Support26407PackingMass.exceptionalFloor ≤ 1) hf)
    · omega
  have binaryEven := Nat.two_pow_mod_two_eq_zero.mpr apos
  have fortyOne : 41^b % 4 = 1 := by
    rw [Nat.pow_mod]
    change 1^b%4=1
    simp
  let k := (41^b+1)/2
  have twice : 2*k = 41^b+1 := by dsimp [k]; omega
  have oddK : k%2=1 := by dsimp [k]; omega
  have oddLeft : ((2^a+1)*k)%2 = 1 := by
    rw [Nat.mul_mod, show (2^a+1)%2=1 by omega, oddK]
  have red : ((2^a+1)*k)*numerator V = 2^a*(41^b*V.prod) := by
    apply Nat.mul_left_cancel (n := 2) (by decide)
    calc
      _ = (2^a+1)*(2*k)*numerator V := by ac_rfl
      _ = (2^a+1)*(41^b+1)*numerator V := by rw [twice]
      _ = 2*2^a*41^b*V.prod := h.balance
      _ = _ := by ac_rfl
  have known : 2^a ∣ numerator V := by
    apply ((coprime_of_odd oddLeft).pow_left a).dvd_of_dvd_mul_left
    rw [red]
    exact Nat.dvd_mul_right _ _
  refine ⟨known, ?_⟩
  intro extra
  have whole : 2^(a+1) ∣ 2^a*(41^b*V.prod) := by
    rw [← red]
    exact Nat.dvd_trans extra (Nat.dvd_mul_left _ _)
  rw [Nat.pow_succ] at whole
  have even := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_of_mul_dvd_mul_left
    (Nat.pow_pos (by decide : 0<2)) whole)
  have oddProd := odd_prod V (fun p hp => ⟨(h.ordinary p hp).1,(h.ordinary p hp).2.1⟩)
  have oddRight : (41^b*V.prod)%2=1 := by
    rw [Nat.mul_mod, show 41^b%2=1 by omega, oddProd]
  omega

#print axioms exact_binary
end Support26407BCDEBeyondExactBinary

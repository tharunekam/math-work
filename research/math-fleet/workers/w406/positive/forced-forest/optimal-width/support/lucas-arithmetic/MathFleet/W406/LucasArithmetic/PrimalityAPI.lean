module
public import Mathlib.NumberTheory.LucasPrimality
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

/-! Prime certificates for the necessary path. The base-256 modular exponent
recursion and its division argument follow W114's original ZeroThree checker.
Each supplied generator and every factor of the group order are checked. -/
namespace MathFleet.W406.PrimeCertificates

open MathFleet.W406.LucasScalars

theorem modPow_eq (n fuel a e : ℕ) (bound : e < 256^fuel) :
    modPow n fuel a e = a^e % n := by
  induction fuel generalizing e with
  | zero =>
    have h : e=0 := by simpa using bound
    simp [h,modPow]
  | succ f ih =>
    by_cases zero : e=0
    · simp [zero,modPow]
    · rw [modPow,if_neg zero]
      have smaller : e/256 < 256^f := by
        rw [pow_succ'] at bound
        exact Nat.div_lt_of_lt_mul bound
      rw [ih (e/256) smaller,Nat.mul_mod,← Nat.pow_mod,← Nat.mul_mod,← pow_mul,← pow_add]
      congr 2
      omega

def PrimeList : List ℕ → Prop
  | [] => True
  | a::xs => a.Prime ∧ PrimeList xs

private theorem memberOfDivides {p : ℕ} (hp : p.Prime) (xs : List ℕ)
    (hprime : PrimeList xs) (hd : p ∣ xs.prod) : p ∈ xs := by
  induction xs with
  | nil =>
    have one : p=1 := Nat.eq_one_of_dvd_one (by simpa using hd)
    exact (hp.ne_one one).elim
  | cons a tail ih =>
    obtain ⟨ha,ht⟩ := hprime
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with left | right
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp ha).mp left))
    · exact List.mem_cons.mpr (Or.inr (ih ht right))

theorem certify (n a : ℕ) (xs : List ℕ) (hx : PrimeList xs) (factor : xs.prod = n-1)
    (bound : n-1 < 256^16)
    (one : modPow n 16 a (n-1) = 1%n)
    (proper : (xs.all (fun p => decide (modPow n 16 a ((n-1)/p) ≠ 1%n))) = true) :
    n.Prime := by
  apply lucas_primality n (a : ZMod n)
  · have residue := (modPow_eq n 16 a (n-1) bound).symm.trans one
    have same := (ZMod.natCast_eq_natCast_iff' (a^(n-1)) 1 n).2 residue
    simpa only [Nat.cast_pow,Nat.cast_one] using same
  · intro p hp hd hpower
    have member := memberOfDivides hp xs hx (factor.symm ▸ hd)
    have different : modPow n 16 a ((n-1)/p) ≠ 1%n :=
      of_decide_eq_true (List.all_eq_true.mp proper p member)
    apply different
    rw [modPow_eq n 16 a _ (lt_of_le_of_lt (Nat.div_le_self _ _) bound)]
    apply (ZMod.natCast_eq_natCast_iff' (a^((n-1)/p)) 1 n).1
    simpa only [Nat.cast_pow,Nat.cast_one] using hpower

theorem certify_of_checks (n a : Nat) (xs : List Nat) (prime : PrimeList xs)
    (checked : checks ⟨n, a, xs⟩ = true) : n.Prime := by
  rcases Bool.and_eq_true.mp checked with ⟨previous, proper⟩
  rcases Bool.and_eq_true.mp previous with ⟨previous, one⟩
  rcases Bool.and_eq_true.mp previous with ⟨factor, bound⟩
  exact certify n a xs prime (of_decide_eq_true factor) (of_decide_eq_true bound)
    (of_decide_eq_true one) proper

#print axioms certify_of_checks
end MathFleet.W406.PrimeCertificates


/- Primality proofs for the retained prime entries. TheBarLab supplied the recurrence;
W114 supplied the original modular arithmetic and certificate data. -/

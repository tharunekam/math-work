import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic

namespace A154258.ExactPeriods

open Function

def step (p : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (x.2, (x.1 + x.2) % p)

def start (p : ℕ) : ℕ × ℕ := (0, 1 % p)

theorem state_at (p n : ℕ) :
    (step p)^[n] (start p) = (Nat.fib n % p, Nat.fib (n+1) % p) := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    apply Prod.ext
    · rfl
    · change (Nat.fib n % p + Nat.fib (n+1) % p) % p = Nat.fib (n+2) % p
      rw [Nat.fib_add_two]
      exact (Nat.add_mod _ _ _).symm

def returns (p n : ℕ) : Prop :=
  Nat.fastFib n % p = 0 ∧ Nat.fastFib (n+1) % p = 1 % p

instance (p n : ℕ) : Decidable (returns p n) := by
  unfold returns
  infer_instance

theorem periodic_iff (p n : ℕ) :
    Function.IsPeriodicPt (step p) n (start p) ↔ returns p n := by
  change (step p)^[n] (start p) = start p ↔ returns p n
  rw [state_at]
  simp only [start, returns, Nat.fastFib_eq, Prod.mk.injEq]

theorem minimalPeriod_of_four_tests {p t a b c d : ℕ} (ht : 0 < t)
    (hit : returns p t)
    (miss : ¬ returns p a ∧ ¬ returns p b ∧ ¬ returns p c ∧ ¬ returns p d)
    (classify : ∀ z : Fin (t+1), z.val ∣ t → ¬ z.val ∣ a → ¬ z.val ∣ b →
      ¬ z.val ∣ c → ¬ z.val ∣ d → z.val = t) :
    Function.minimalPeriod (step p) (start p) = t := by
  let z := Function.minimalPeriod (step p) (start p)
  have divides : z ∣ t := ((periodic_iff p t).2 hit).minimalPeriod_dvd
  have small : z < t + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd ht divides)
  have absent (n : ℕ) (h : ¬ returns p n) : ¬ z ∣ n := by
    intro hd
    exact h ((periodic_iff p n).1 (Function.isPeriodicPt_iff_minimalPeriod_dvd.2 hd))
  exact classify ⟨z, small⟩ divides (absent a miss.1) (absent b miss.2.1)
    (absent c miss.2.2.1) (absent d miss.2.2.2)

def modulus3534 : ℕ := 7775640548032825181206278551939224814257160304945415707419284315167751297293886060230202891646394487545354524976237075186173138683089638115078264561079946085052826905697062651407773969391428290029535103926186217493924314367001

def modulus5394 : ℕ := 341865077974507429448626544056551654066759300437925035048260861235241562029487370819479338787463617170030726181593301779324090133119734984349082730056820417404421354871591402721392779134494297009574689619001013999192110736478045321224626141715286346444356950641951844629023540791097261661156574918322130891143333034911

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem period3534 : Function.minimalPeriod (step modulus3534) (start modulus3534) = 3534 := by
  apply minimalPeriod_of_four_tests (a := 1767) (b := 1178) (c := 186) (d := 114) <;> decide

theorem period5394 : Function.minimalPeriod (step modulus5394) (start modulus5394) = 5394 := by
  apply minimalPeriod_of_four_tests (a := 2697) (b := 1798) (c := 186) (d := 174) <;> decide

end A154258.ExactPeriods

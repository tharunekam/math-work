import Mathlib

namespace A379773

def scanPrime (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 => if a.Prime then a else scanPrime (a + 1) n

def prime : ℕ → ℕ
  | 0 => 2
  | i+1 => scanPrime (prime i+1) (prime i)

theorem scanPrime_spec {a n w : ℕ} (hw : w.Prime) (ha : a ≤ w) (hn : w ≤ a+n) :
    (scanPrime a n).Prime ∧ a ≤ scanPrime a n ∧ scanPrime a n ≤ w := by
  induction n generalizing a with
  | zero => simpa [scanPrime,show a=w by omega] using hw
  | succ n ih =>
    rw [scanPrime]
    split_ifs with h
    · exact ⟨h,le_rfl,ha⟩
    · obtain hne : a ≠ w := fun h' => h (h' ▸ hw)
      obtain ⟨hh,hl,hu⟩ := ih (a:=a+1) (by omega) (by omega)
      exact ⟨hh,by omega,hu⟩

theorem prime_eq_nth (i : ℕ) : prime i = Nat.nth Nat.Prime i := by
  induction i with
  | zero => simp [prime]
  | succ i ih =>
    have hinf := Nat.infinite_setOfPred_prime
    have hp : (Nat.nth Nat.Prime i).Prime := Nat.nth_mem_of_infinite hinf i
    have hq : (Nat.nth Nat.Prime (i+1)).Prime := Nat.nth_mem_of_infinite hinf (i+1)
    have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i+1) := Nat.nth_strictMono hinf (Nat.lt_succ_self i)
    obtain ⟨w,hw,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul _ hp.ne_zero
    have hmin := (Nat.isLeast_nth_of_infinite (n:=i+1) hinf).2
    have hle : Nat.nth Nat.Prime (i+1) ≤ w := hmin ⟨hw,fun j hj =>
      (Nat.nth_monotone hinf (show j ≤ i by omega)).trans_lt h1⟩
    rw [prime,ih]
    have hh := scanPrime_spec hq (by omega : Nat.nth Nat.Prime i+1 ≤ _) (by omega :
      Nat.nth Nat.Prime (i+1) ≤ (Nat.nth Nat.Prime i+1)+Nat.nth Nat.Prime i)
    exact le_antisymm hh.2.2 (hmin ⟨hh.1,fun j hj =>
      (Nat.nth_monotone hinf (show j ≤ i by omega)).trans_lt hh.2.1⟩)

theorem prime_prime (i : ℕ) : (prime i).Prime :=
  prime_eq_nth i ▸ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

theorem prime_strictMono : StrictMono prime := by
  intro i j hij
  simpa only [prime_eq_nth] using Nat.nth_strictMono Nat.infinite_setOfPred_prime hij

def valueFrom (i : ℕ) : List ℕ → ℕ
  | [] => 1
  | e :: es => prime i ^ e * valueFrom (i+1) es

def value := valueFrom 0

def score (es : List ℕ) : ℕ :=
  es.prod + (es.map (· / 2)).prod - (es.map (· - 1)).prod -
    (es.map fun a => a / 2 + 1).prod

def Admissible (es : List ℕ) : Prop :=
  2 ≤ es.length ∧ (∀ e ∈ es, 1 ≤ e) ∧ ∃ e ∈ es, 3 ≤ e

def Shape (es : List ℕ) : Prop :=
  es.Pairwise (· ≥ ·) ∧ (∀ e ∈ es, 2 ≤ e) ∧ ∃ e ∈ es, 3 ≤ e

def Capped (es : List ℕ) : Prop :=
  ∀ (i : Fin es.length) (l : ℕ),
    prime es.length * prime (es.length+1) < prime i.val ^ l → es[i] ≤ 2*l+1

def Dominated (es : List ℕ) : Prop :=
  ∃ v : List ℕ, Admissible v ∧ value v < value (es++[1]) ∧ score (es++[1]) ≤ score v

end A379773

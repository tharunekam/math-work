module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Dvd
public import Init.ByCases
public import Init.RCases
public import Init.Omega

@[expose] public section

namespace DirectReturnEndpointSieve

/-- Test `2^h` consecutive possible divisors, starting at `lo`. -/
def free (n lo : Nat) : Nat → Bool
  | 0 => n % lo != 0
  | h + 1 => free n lo h && free n (lo + 2^h) h

theorem free_join (n lo h : Nat) (left : free n lo h = true)
    (right : free n (lo + 2^h) h = true) : free n lo (h+1) = true := by
  simp only [free, Bool.and_eq_true]
  exact ⟨left, right⟩

theorem free_sound (n lo h d : Nat) (ok : free n lo h = true)
    (start : lo ≤ d) (stop : d < lo + 2^h) : ¬ d ∣ n := by
  induction h generalizing lo with
  | zero =>
    have eq : d = lo := by simp only [Nat.pow_zero] at stop; omega
    subst d
    intro hd
    have he := Nat.mod_eq_zero_of_dvd hd
    simp [free, he] at ok
  | succ h ih =>
    simp only [free, Bool.and_eq_true] at ok
    rw [Nat.pow_succ] at stop
    by_cases left : d < lo + 2^h
    · exact ih lo ok.1 start left
    · exact ih (lo + 2^h) ok.2 (by omega) (by omega)

/-- A prime has precisely the two positive divisors `1` and itself. -/
def PrimeDivisors (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

theorem prime_by_sieve {n bound : Nat} (positive : 2 ≤ n)
    (sq : n < (bound+1)*(bound+1))
    (tested : ∀ d, 2 ≤ d → d ≤ bound → ¬ d ∣ n) : PrimeDivisors n := by
  refine ⟨positive, ?_⟩
  intro d hd
  obtain ⟨e, he⟩ := hd
  by_cases d1 : d = 1
  · exact Or.inl d1
  by_cases e1 : e = 1
  · exact Or.inr (by simpa [e1] using he.symm)
  have dp : 2 ≤ d := by
    by_cases h : d = 0
    · simp [h] at he; omega
    · omega
  have ep : 2 ≤ e := by
    by_cases h : e = 0
    · simp [h] at he; omega
    · omega
  have de : d ∣ n := ⟨e, he⟩
  have ed : e ∣ n := ⟨d, by simpa [Nat.mul_comm] using he⟩
  by_cases smallD : d ≤ bound
  · exact False.elim (tested d dp smallD de)
  by_cases smallE : e ≤ bound
  · exact False.elim (tested e ep smallE ed)
  have both := Nat.mul_le_mul (show bound+1 ≤ d by omega) (show bound+1 ≤ e by omega)
  omega

end DirectReturnEndpointSieve

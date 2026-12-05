import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

namespace A154258.StateGCD

def advance {α : Type*} (f : α → α) : ℕ → α → α
  | 0, x => x
  | n+1, x => f (advance f n x)

theorem advance_add {α : Type*} (f : α → α) (x : α) (m n : ℕ) :
    advance f (m+n) x = advance f n (advance f m x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (advance f (m+n) x) = f (advance f n (advance f m x))
    rw [ih]

theorem advance_multiple {α : Type*} (f : α → α) (x : α) (t : ℕ)
    (ret : advance f t x = x) (k : ℕ) : advance f (t*k) x = x := by
  induction k with
  | zero => simp [advance]
  | succ k ih => rw [Nat.mul_succ, advance_add, ih, ret]

/-- The return times of a deterministic orbit are the multiples of the
least positive time at which its starting state returns. -/
theorem return_iff_dvd {α : Type*} (f : α → α) (x : α) (t d : ℕ)
    (ht : 0 < t) (ret : advance f t x = x)
    (minimal : ∀ n, 0 < n → n < t → advance f n x ≠ x) :
    advance f d x = x ↔ t ∣ d := by
  constructor
  · intro hd
    have decomposition : t*(d/t) + d%t = d := by
      rw [Nat.add_comm, Nat.mod_add_div]
    have short : advance f (d%t) x = x := by
      calc
        advance f (d%t) x = advance f (d%t) (advance f (t*(d/t)) x) := by
          rw [advance_multiple f x t ret]
        _ = advance f (t*(d/t) + d%t) x := (advance_add f x _ _).symm
        _ = x := by rw [decomposition, hd]
    by_cases hz : d%t = 0
    · exact Nat.dvd_of_mod_eq_zero hz
    · exact False.elim (minimal _ (Nat.pos_of_ne_zero hz) (Nat.mod_lt _ ht) short)
  · rintro ⟨k, rfl⟩
    exact advance_multiple f x t ret k

def state (p n : ℕ) : ℕ × ℕ := (Nat.fib n % p, Nat.fib (n+1) % p)

def step (p : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (x.2, (x.1+x.2)%p)

theorem advance_eq_state (p n : ℕ) : advance (step p) n (state p 0) = state p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [advance, ih]
    apply Prod.ext
    · rfl
    · change (Nat.fib n % p + Nat.fib (n+1) % p) % p = Nat.fib (n+2) % p
      rw [Nat.fib_add_two, ← Nat.add_mod]

def stateGcd (d : ℕ) : ℕ := (Nat.fib d).gcd (Nat.fib (d+1)-1)

def LeastStatePeriod (p t : ℕ) : Prop :=
  0 < t ∧ state p t = state p 0 ∧ ∀ n, 0 < n → n < t → state p n ≠ state p 0

theorem state_return_iff (p d : ℕ) : state p d = state p 0 ↔ p ∣ stateGcd d := by
  have hpos : 1 ≤ Nat.fib (d+1) := Nat.fib_pos.mpr (Nat.succ_pos d)
  simp only [state, stateGcd, Nat.fib_zero, Nat.zero_add, Nat.fib_one, Prod.mk.injEq,
    Nat.zero_mod, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨Nat.dvd_of_mod_eq_zero ha, (Nat.modEq_iff_dvd' hpos).mp hb.symm⟩
  · rintro ⟨ha, hb⟩
    exact ⟨Nat.mod_eq_zero_of_dvd ha, ((Nat.modEq_iff_dvd' hpos).mpr hb).symm⟩

theorem period_dvd_iff_stateGcd {p t : ℕ} (period : LeastStatePeriod p t) (d : ℕ) :
    t ∣ d ↔ p ∣ stateGcd d := by
  rcases period with ⟨ht, hit, minimal⟩
  have ret : advance (step p) t (state p 0) = state p 0 := by
    rw [advance_eq_state, hit]
  have first : ∀ n, 0 < n → n < t → advance (step p) n (state p 0) ≠ state p 0 := by
    intro n hn hnt
    rw [advance_eq_state]
    exact minimal n hn hnt
  rw [← return_iff_dvd (step p) (state p 0) t d ht ret first, advance_eq_state,
    state_return_iff]

/-- The chosen residue at each odd prime is the input modulo that prime. -/
theorem coprime_residual_of_escape {n b g : ℕ} (hbn : b ≤ n) (hodd : ¬2 ∣ n-b)
    (avoid : ∀ p, p.Prime → p ≠ 2 → p ∣ g → ¬ b ≡ n [MOD p]) :
    Nat.Coprime (n-b) g := by
  change Nat.gcd (n-b) g = 1
  by_contra h
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd h
  have left : p ∣ n-b := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have right : p ∣ g := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have pne : p ≠ 2 := by
    rintro rfl
    exact hodd left
  exact avoid p hp pne right ((Nat.modEq_iff_dvd' hbn).mpr left)

theorem escaping_factor_period {n b p t d : ℕ} (hp : p.Prime)
    (period : LeastStatePeriod p t) (factor : p ∣ n-b)
    (coprime : Nat.Coprime (n-b) (stateGcd d)) : ¬ t ∣ d := by
  intro htd
  have divides := Nat.dvd_gcd factor ((period_dvd_iff_stateGcd period d).mp htd)
  change Nat.gcd (n-b) (stateGcd d) = 1 at coprime
  rw [coprime] at divides
  exact hp.not_dvd_one divides

end A154258.StateGCD

#print axioms A154258.StateGCD.period_dvd_iff_stateGcd
#print axioms A154258.StateGCD.coprime_residual_of_escape
#print axioms A154258.StateGCD.escaping_factor_period

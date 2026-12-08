import Mathlib

namespace A154258.PrimeSquareAlternatives

theorem fib_period_six (n : ℕ) :
    Nat.fib (n+24) % 6 = Nat.fib n % 6 ∧
    Nat.fib (n+25) % 6 = Nat.fib (n+1) % 6 := by
  induction n with
  | zero => decide
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change Nat.fib (n+24+2) % 6 = Nat.fib (n+2) % 6
    rw [Nat.fib_add_two (n := n+24), Nat.fib_add_two (n := n)]
    omega

theorem fib_period_multiples (a k : ℕ) : Nat.fib (a+24*k) % 6 = Nat.fib a % 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a+24*(k+1)=a+24*k+24 by omega, (fib_period_six _).1, ih]

theorem fib_six_seed (v : Fin 6) : ∃ a : ℕ, Nat.fib a % 6 = v.val := by
  fin_cases v
  · exact ⟨12, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨5, by decide⟩

theorem fib_growth_pair (n : ℕ) : 1 ≤ Nat.fib (n+1) ∧ n+1 ≤ Nat.fib (n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    constructor
    · change 1 ≤ Nat.fib (n+2)
      omega
    · change n+2 ≤ Nat.fib (n+1+2)
      rw [Nat.fib_add_two (n := n+1)]
      omega

theorem square_mod_three (z : ℤ) : z^2 % 3 = 0 ∨ z^2 % 3 = 1 := by
  rw [pow_two, Int.mul_emod]
  have cases_z : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases cases_z with h | h | h <;> rw [h] <;> decide

theorem nonsquare_of_two_mod_six (D : ℕ) (hD : D%6=2) :
    ∀ z : ℤ, z^2 ≠ (D:ℤ) := by
  intro z hz
  have hs := square_mod_three z
  rw [hz] at hs
  omega

/-- An arbitrarily late ordinary Fibonacci shift, with squared index two,
has a positive nonsquare displacement from every original H2 offset. -/
theorem arbitrarily_late_competitor (u K : ℕ) :
    ∃ s D : ℕ, K ≤ s ∧ 2 ≤ s ∧ 0 < D ∧ D%6=2 ∧
      Nat.fib s + (Nat.fib 2)^2 = u+D ∧ ∀ z : ℤ, z^2 ≠ (D:ℤ) := by
  obtain ⟨a,ha⟩ := fib_six_seed ⟨(u+1)%6, by omega⟩
  change Nat.fib a % 6 = (u+1)%6 at ha
  let s := a+24*(K+u+1)
  have hs : Nat.fib s % 6 = (u+1)%6 := (fib_period_multiples a _).trans ha
  have size : s ≥ K+u+2 := by dsimp [s]; omega
  have growth := (fib_growth_pair (s-2)).2
  rw [show s-2+2=s by omega] at growth
  let D := Nat.fib s+1-u
  have positive : 0<D := by dsimp [D]; omega
  have residue : D%6=2 := by dsimp [D]; omega
  refine ⟨s,D,by omega,by omega,positive,residue,?_,nonsquare_of_two_mod_six D residue⟩
  change Nat.fib s+1 = u+D
  dsimp [D]
  omega

/-- A unit avoiding the competitor's quadratic at every prime: 1 or 2 suffices. -/
theorem prime_unit_witness (D p : ℕ) (hD : D%6=2) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0<a ∧ a<p ∧ a^2 % p ≠ D % p := by
  have lower := hp.two_le
  have ne_four : p ≠ 4 := by
    intro e
    subst p
    exact (by decide : ¬ Nat.Prime 4) hp
  by_cases small_two : p=2
  · subst p
    refine ⟨1, by decide, by decide, ?_⟩
    change 1 ≠ D%2
    omega
  by_cases small_three : p=3
  · subst p
    refine ⟨1, by decide, by decide, ?_⟩
    change 1 ≠ D%3
    omega
  have large : 5≤p := by omega
  by_cases e : D%p=1
  · refine ⟨2, by decide, by omega, ?_⟩
    change 4%p ≠ D%p
    rw [Nat.mod_eq_of_lt (by omega : 4<p),e]
    decide
  · refine ⟨1, by decide, by omega, ?_⟩
    change 1%p ≠ D%p
    rw [Nat.mod_eq_of_lt (by omega : 1<p)]
    exact Ne.symm e

theorem competitor_reconstruction (u s D m : ℕ)
    (hs : Nat.fib s+(Nat.fib 2)^2=u+D) (hd : D≤m^2) :
    (m^2-D) + Nat.fib s + (Nat.fib 2)^2 = m^2+u := by
  omega

end A154258.PrimeSquareAlternatives

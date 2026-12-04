import Mathlib

namespace LiftedRowCover

/-- A pair of adjacent Fibonacci residues fixes the continuation of the recurrence. -/
def PairEq (q a b : ℕ) : Prop :=
  Nat.ModEq q (Nat.fib a) (Nat.fib b) ∧ Nat.ModEq q (Nat.fib (a + 1)) (Nat.fib (b + 1))

/-- Both sides of this finite check can be reduced by the Lean kernel. -/
def Returns (q T : ℕ) : Prop :=
  Nat.fastFib T % q = 0 % q ∧ Nat.fastFib (T + 1) % q = 1 % q

private theorem pair_next {q a b : ℕ} (h : PairEq q a b) : PairEq q (a + 1) (b + 1) := by
  refine ⟨h.2, ?_⟩
  change Nat.ModEq q (Nat.fib (a + 2)) (Nat.fib (b + 2))
  rw [Nat.fib_add_two, Nat.fib_add_two]
  exact h.1.add h.2

private theorem pair_shift {q a b : ℕ} (h : PairEq q a b) (t : ℕ) :
    PairEq q (a + t) (b + t) := by
  induction t with
  | zero => simpa using h
  | succ t ih => exact pair_next ih

private theorem pair_trans {q a b c : ℕ} (h : PairEq q a b) (g : PairEq q b c) :
    PairEq q a c := ⟨h.1.trans g.1, h.2.trans g.2⟩

private theorem pair_multiple {q T : ℕ} (ret : PairEq q T 0) (k : ℕ) :
    PairEq q (T * k) 0 := by
  induction k with
  | zero => simp [PairEq, Nat.ModEq]
  | succ k ih =>
    have next := pair_shift ret (T * k)
    rw [Nat.zero_add, Nat.add_comm T (T * k)] at next
    simpa only [Nat.mul_succ] using pair_trans next ih

/-- A single checked return pair controls the Fibonacci residue at every index. -/
theorem fiber_period {q T : ℕ} (ret : Returns q T) (s : ℕ) :
    Nat.ModEq q (Nat.fib s) (Nat.fib (s % T)) := by
  have cycle : PairEq q T 0 := by
    simpa [Returns, PairEq, Nat.ModEq, Nat.fastFib_eq] using ret
  have shift := pair_shift (pair_multiple cycle (s / T)) (s % T)
  have answer : PairEq q s (s % T) := by
    simpa only [Nat.div_add_mod, Nat.zero_add] using shift
  exact answer.1

/-- The coarse modulus separates a candidate divisor from the residual itself. -/
structure Coarse (M R B R₀ P : ℕ) : Prop where
  divides : B ∣ M
  residue : R % B = R₀
  cycle : Returns B P

/-- One such record can serve many index/shift points, without primality of q. -/
structure Factor (M q T : ℕ) : Prop where
  nontrivial : 1 < q
  divides : q ∣ M
  cycle : Returns q T

/-- For the specified lift, q divides the residual, and equality is impossible modulo B. -/
structure Point (M R B R₀ P k j d h q : ℕ) : Prop where
  factor : Factor M q (P * k)
  hits : (Nat.fastFib (j + P * h) + d) % q = R % q
  separated : (q + (Nat.fastFib j % B) + d) % B ≠ R₀

theorem reject_point {M R B R₀ P k j d h q n p s : ℕ}
    (base : Coarse M R B R₀ P) (w : Point M R B R₀ P k j d h q)
    (hn : n % M = R) (hp : Nat.Prime p) (hj : s % P = j) (hh : s / P % k = h) :
    n ≠ p + Nat.fib s + d := by
  intro hsum
  have hnM : Nat.ModEq M n R := by
    change n % M = R % M
    rw [← hn, Nat.mod_mod]
  have hfq := fiber_period w.factor.cycle s
  rw [Nat.mod_mul, hj, hh] at hfq
  have localHit : Nat.ModEq q (Nat.fib (j + P * h) + d) R := by
    simpa only [Nat.ModEq, Nat.fastFib_eq] using w.hits
  have hqd : Nat.ModEq q (Nat.fib s + d) R := (hfq.add_right d).trans localHit
  have hcancel : Nat.ModEq q (p + (Nat.fib s + d)) (Nat.fib s + d) := by
    have hit := (hnM.of_dvd w.factor.divides).trans hqd.symm
    simpa only [hsum, Nat.add_assoc] using hit
  have hp0 : Nat.ModEq q p 0 := by
    apply Nat.ModEq.add_right_cancel' (Nat.fib s + d)
    simpa only [Nat.zero_add] using hcancel
  have hqp : q = p :=
    (hp.eq_one_or_self_of_dvd q (Nat.modEq_zero_iff_dvd.mp hp0)).resolve_left
      (by have nontrivial := w.factor.nontrivial; omega)
  have hfb := fiber_period base.cycle s
  rw [hj] at hfb
  have hfB : Nat.ModEq B (Nat.fastFib j % B) (Nat.fib s) := by
    rw [Nat.fastFib_eq]
    exact (Nat.mod_modEq _ _).trans hfb.symm
  have impossible : Nat.ModEq B (q + (Nat.fastFib j % B) + d) n := by
    rw [hqp, hsum]
    exact (hfB.add_left p).add_right d
  exact w.separated (Eq.trans impossible (Eq.trans (hnM.of_dvd base.divides) base.residue))

/-- Discharge one coarse hole after checking k point records with potentially different divisors. -/
theorem reject_hole {M R B R₀ P k j d n p s : ℕ}
    (base : Coarse M R B R₀ P) (hk : 0 < k)
    (points : ∀ h < k, ∃ q, Point M R B R₀ P k j d h q)
    (hn : n % M = R) (hp : Nat.Prime p) (hj : s % P = j) :
    n ≠ p + Nat.fib s + d := by
  obtain ⟨q, w⟩ := points (s / P % k) (Nat.mod_lt _ hk)
  exact reject_point base w hn hp hj rfl

end LiftedRowCover

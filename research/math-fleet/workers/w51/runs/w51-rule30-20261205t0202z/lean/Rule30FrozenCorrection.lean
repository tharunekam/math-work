import Rule30WestEdgeReadout

/-!
# Stabilization of the finitely many west-boundary corrections

The period bound used below is the left-diagonal clock of the Rule30PrizeKit
(`Rule30FiniteDiagonals.Ld_uniform_period`, revision b388c9f). The short Boolean
argument connects that bound directly to the canonical Formal Conjectures state.
For lag p, the correction at each of the final p ages of a dyadic block becomes
a fixed computable bit once the exponent reaches p−1.
-/

namespace W51.FrozenCorrection

open W51.WestEdgeReadout

/-- West-edge diagonal of the single-seed spacetime diagram. -/
def west (r t : ℕ) : Bool := Rule30.state t ((r : ℤ) - (t : ℤ))

private def word (f : ℕ → Bool → Bool) (t : ℕ) : ℕ → Bool → Bool
  | 0 => id
  | n + 1 => f (t + n) ∘ word f t n

private theorem word_run {x : ℕ → Bool} {f : ℕ → Bool → Bool}
    (step : ∀ u, x (u+1) = f u (x u)) (t n : ℕ) :
    x (t+n) = word f t n (x t) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, step (t+n), ih]; rfl

private theorem word_repeat {f : ℕ → Bool → Bool} {T P : ℕ}
    (clock : ∀ u, T ≤ u → f (u+P) = f u) {t : ℕ} (ht : T ≤ t) (n : ℕ) :
    word f (t+P) n = word f t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [word]
    rw [show t+P+n = t+n+P by omega, clock (t+n) (by omega), ih]

private theorem triple (f : Bool → Bool) (b : Bool) : f (f (f b)) = f b := by
  cases h0 : f false <;> cases h1 : f true <;> cases b <;> simp [h0,h1]

/-- Starting one driver period past its onset, a one-bit transducer repeats
after two driver periods. The transition map may vary throughout the period. -/
private theorem periodic_drive {x : ℕ → Bool} {f : ℕ → Bool → Bool} {T P : ℕ}
    (step : ∀ u, x (u+1) = f u (x u))
    (clock : ∀ u, T ≤ u → f (u+P) = f u) (t : ℕ) (ht : T+P ≤ t) :
    x (t+2*P) = x t := by
  let s := t-P
  have hs : T ≤ s := by dsimp [s]; omega
  have end1 : s+P=t := by dsimp [s]; omega
  let F := word f s P
  have one : x (s+P) = F (x s) := word_run step s P
  have two : x ((s+P)+P) = F (x (s+P)) := by
    rw [word_run step (s+P) P, word_repeat clock hs P]
  have three : x (((s+P)+P)+P) = F (x ((s+P)+P)) := by
    rw [word_run step ((s+P)+P) P,
      word_repeat clock (show T ≤ s+P by omega) P, word_repeat clock hs P]
  calc
    x (t+2*P) = x (((s+P)+P)+P) := by rw [end1]; exact congrArg x (by omega)
    _ = F (F (F (x s))) := by rw [three, two, one]
    _ = F (x s) := triple _ _
    _ = x t := one.symm.trans (congrArg x end1)

private theorem west_zero (t : ℕ) : west 0 t = true := by
  simpa [west] using W51.Rule30Strip.left_edge t

private theorem west_one (t : ℕ) : west 1 (t+1) = true := by
  change Rule30.state (t+1) ((1 : ℤ) - ((t+1 : ℕ) : ℤ)) = true
  rw [show (1 : ℤ) - ((t+1 : ℕ) : ℤ) = -(t : ℤ) by omega,
    Rule30.state_succ, Rule30.step,
    W51.Rule30Strip.left_exterior t (-(t : ℤ)-1) (by omega), W51.Rule30Strip.left_edge t]
  rfl

private theorem west_step (r t : ℕ) : west (r+2) (t+1) =
    xor (west r t) (west (r+1) t || west (r+2) t) := by
  have step := W51.WestClockPivots.singleton_follows (0 : ℤ) 0 t r
  simpa [W51.WestClockPivots.singleton, west, sub_eq_add_neg, add_comm] using step

private def Clock (r : ℕ) : Prop :=
  ∀ t, 2^r-1 ≤ t → west r (t+2^r) = west r t

theorem west_clock (r : ℕ) : Clock r := by
  have pair : ∀ j, Clock j ∧ Clock (j+1) := by
    intro j
    induction j with
    | zero =>
      constructor
      · intro t _
        rw [west_zero, west_zero]
      · intro t ht
        change 1 ≤ t at ht
        obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        change west 1 (s+1+2) = west 1 (s+1)
        exact (west_one (s+2)).trans (west_one s).symm
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      let P := 2^(j+1)
      have hP : 0 < P := Nat.two_pow_pos _
      have prev : P = 2^j + 2^j := by dsimp [P]; rw [pow_succ]; omega
      have next : 2^(j+2) = 2*P := by dsimp [P]; rw [show j+2=(j+1)+1 by omega, pow_succ]; omega
      have small : ∀ u, P-1 ≤ u → west j (u+P) = west j u := by
        intro u hu
        rw [prev, ← Nat.add_assoc, ih.1 (u+2^j) (by omega), ih.1 u (by omega)]
      intro t ht
      change 2^(j+2)-1 ≤ t at ht
      change west (j+2) (t+2^(j+2)) = west (j+2) t
      rw [next] at ht ⊢
      refine periodic_drive (f := fun u b => xor (west j u) (west (j+1) u || b))
        (T := P-1) (P := P) (west_step j) ?_ t (by omega)
      intro u hu
      funext b
      rw [small u hu, ih.2 u hu]
  exact (pair r).1

private theorem shift_west (r k t : ℕ) (ht : 2^r-1 ≤ t) :
    west r (t+k*2^r) = west r t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, west_clock r (t+k*2^r) (by omega), ih]

/-- The one value needed for boundary depth r, independent of the later scale. -/
def fixedBit (r : ℕ) : Bool := west r (2^r + r)

theorem dyadic_read (r h : ℕ) (le : r ≤ h) : west r (2^h+r) = fixedBit r := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos a))
  have ages : 2^(r+a)+r = (2^r+r)+m*2^r := by
    rw [pow_add, hm, Nat.mul_succ]
    ring
  rw [ages]
  exact shift_west r m (2^r+r)
    ((Nat.sub_le (2^r) 1).trans (Nat.le_add_right (2^r) r))

private theorem pow_bound (h : ℕ) : h+1 ≤ 2^h := by
  induction h with
  | zero => decide
  | succ h ih => rw [pow_succ]; omega

theorem correction_frozen (p b h : ℕ) (hb : 1 ≤ b) (bp : b ≤ p)
    (large : p-1 ≤ h) : correction (2*2^h-b) p h = fixedBit (p-b) := by
  have lower := pow_bound h
  have fits : b ≤ 2^h := by omega
  have age : 2*2^h-b+p-2^h = 2^h+(p-b) := by omega
  have z : ((p-b : ℕ) : ℤ) - ((2^h+(p-b) : ℕ) : ℤ) = -((2^h : ℕ) : ℤ) := by omega
  simpa only [correction, age, west, z] using dyadic_read (p-b) h (by omega)

/-- All of the last p lag tests use the same p-bit table at every h ≥ p−1. -/
theorem lag_at_predecessor (p b h : ℕ) (hb : 1 ≤ b) (bp : b ≤ p)
    (large : p-1 ≤ h) :
    (Rule30.centerColumn (2*2^h-b+p) ≠ Rule30.centerColumn (2*2^h-b)) ↔
      xor (report (2*2^h-b) h) (report (2*2^h-b+p) h) ≠ fixedBit (p-b) := by
  have lower := pow_bound h
  have m := lag_iff (2*2^h-b) p h (by omega) (by omega)
  rwa [correction_frozen p b h hb bp large] at m

end W51.FrozenCorrection

import Rule30RootCriterion
import Rule30FrontRadii

/-! The true singleton has periodic right diagonals. For that established
fact see the Rule 30 Prize sponsor's Rule30RightPeriods. We combine a
self-contained power-of-two bound with the rightmost discrepancy of two
driven eastern evolutions to sample errors of a hypothetical center clock. -/

namespace W51.DyadicDetector
open W51.ForcedEast W51.RootCriterion

private def rightBit (i : ℤ) (t : ℕ) := Rule30.state t ((t : ℤ) - i)

private theorem right_step (i : ℤ) (t : ℕ) :
    rightBit i (t+1) = xor (rightBit i t) (rightBit (i-1) t || rightBit (i-2) t) := by
  unfold rightBit
  rw [Rule30.state_succ]
  unfold Rule30.step
  have h0 : ((t+1 : ℕ) : ℤ) - i - 1 = (t : ℤ) - i := by omega
  have h1 : ((t+1 : ℕ) : ℤ) - i = (t : ℤ) - (i-1) := by omega
  have h2 : ((t+1 : ℕ) : ℤ) - i + 1 = (t : ℤ) - (i-2) := by omega
  rw [h0, h2, h1]

private theorem xor_pair (a b c : Bool) :
    xor (xor a c) (xor b c) = xor a b := by cases a <;> cases b <;> cases c <;> rfl

private theorem xor_recover (a b c : Bool) (h : xor a b = xor b c) :
    a = c := by cases a <;> cases b <;> cases c <;> simp_all

private theorem period_double (x f : ℕ → Bool) (P : ℕ)
    (step : ∀ t, x (t+1) = xor (x t) (f t))
    (per : ∀ t, f (t+P) = f t) (t : ℕ) : x (t+(P+P)) = x t := by
  have diff (u : ℕ) : xor (x (u+P)) (x u) = xor (x P) (x 0) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [show u+1+P = u+P+1 by omega, step (u+P), step u, per u, xor_pair, ih]
  rw [← Nat.add_assoc]
  exact xor_recover _ _ _ ((diff (t+P)).trans (diff t).symm)

private theorem right_period (d : ℕ) (i : ℤ) (hi : i ≤ (d : ℤ)) (t : ℕ) :
    rightBit i (t + 2^d) = rightBit i t := by
  induction d generalizing i t with
  | zero =>
    have e1 : rightBit (i-1) t = false := W51.TwoFronts.right_exterior _ _ (by omega)
    have e2 : rightBit (i-2) t = false := W51.TwoFronts.right_exterior _ _ (by omega)
    simp [right_step, e1, e2]
  | succ d ih =>
    rw [pow_succ, Nat.mul_two]
    apply period_double (rightBit i)
      (fun u => rightBit (i-1) u || rightBit (i-2) u) (2^d) (right_step i)
    intro u
    rw [ih (i-1) (by omega) u, ih (i-2) (by omega) u]

/-- Depth d resets to its initially white value at absolute time 2^d. -/
theorem singleton_dyadic_white (d : ℕ) (hd : 0 < d) :
    Rule30.state (2^d) (((2^d : ℕ) : ℤ) - (d : ℤ)) = false := by
  change rightBit (d : ℤ) (2^d) = false
  have h := right_period d (d : ℤ) (by omega) 0
  simpa only [Nat.zero_add] using
    (show rightBit (d : ℤ) (0+2^d) = false from
      h.trans (by simp [rightBit, Rule30.state, hd.ne']))

theorem equal_interior (w v a : ℕ → Bool) (s : ℕ)
    (h : ∀ u < s, w u = v u) : ∀ j, east w a s (j+1) = east v a s (j+1) := by
  induction s with
  | zero => intro j; rfl
  | succ s ih =>
    have mid := ih (fun u hu => h u (by omega))
    have eqs (i : ℕ) : east w a s i = east v a s i := by
      cases i with
      | zero => simpa only [east_zero] using h s (by omega)
      | succ j => exact mid j
    intro j
    rw [east_succ, east_succ, eqs j, eqs (j+1), eqs (j+2)]

private theorem xor_ne (a b c : Bool) (h : a ≠ b) : xor a c ≠ xor b c := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

/-- A first boundary error propagates along its fastest eastern ray.
Later boundary values can be arbitrary. -/
theorem rightmost_error (w v a : ℕ → Bool) (s k : ℕ)
    (h : ∀ u < s, w u = v u) (hs : w s ≠ v s) :
    east w a (s+k) k ≠ east v a (s+k) k ∧
    ∀ i, k < i → east w a (s+k) i = east v a (s+k) i := by
  induction k with
  | zero =>
    refine ⟨by simpa only [Nat.add_zero, east_zero] using hs, ?_⟩
    intro i hi
    cases i with
    | zero => omega
    | succ j => exact equal_interior w v a s h j
  | succ k ih =>
    obtain ⟨bad, above⟩ := ih
    constructor
    · rw [Nat.add_succ, east_succ, east_succ, above (k+1) (by omega), above (k+2) (by omega)]
      exact xor_ne _ _ _ bad
    · intro i hi
      cases i with
      | zero => omega
      | succ j =>
        rw [Nat.add_succ, east_succ, east_succ, above j (by omega),
          above (j+1) (by omega), above (j+2) (by omega)]

def probe (N p d : ℕ) : Bool :=
  east (guess N p) (fun j => Rule30.state N ((j+1 : ℕ) : ℤ))
    (2^d - N) (2^d - d)

theorem le_pow (d : ℕ) : d ≤ 2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    have h : 0 < 2^d := by positivity
    rw [pow_succ]
    omega

/-- The depth determined by the first incorrect clock sample is a black
dyadic probe. Both inputs to the probe are available at the restart. -/
theorem first_error_black (N p s : ℕ)
    (h : ∀ u < s, guess N p u = Rule30.centerColumn (N+u))
    (hs : guess N p s ≠ Rule30.centerColumn (N+s)) :
    probe N p (N+s) = true := by
  have hd : 0 < N+s := by
    by_contra! hzero
    have h0 : s = 0 := by omega
    subst s
    simp [guess] at hs
  let d := N+s
  let k := 2^d - d
  have bound := le_pow d
  have ht : N+(s+k) = 2^d := by dsimp [k,d] at *; omega
  have ht' : 2^d-N = s+k := by omega
  have hx : (k : ℤ) = ((2^d : ℕ) : ℤ) - (d : ℤ) := by
    change ((2^d-d : ℕ) : ℤ) = ((2^d : ℕ) : ℤ)-(d : ℤ)
    exact Nat.cast_sub bound
  have bad := (rightmost_error (guess N p) (fun u => Rule30.centerColumn (N+u))
    (fun j => Rule30.state N ((j+1 : ℕ) : ℤ)) s k h hs).1
  rw [canonical_restart, ht, hx, singleton_dyadic_white d hd] at bad
  unfold probe
  change east (guess N p) _ (2^d-N) k = true
  rw [ht']
  cases he : east (guess N p) (fun j => Rule30.state N ((j+1 : ℕ) : ℤ)) (s+k) k <;> simp_all

private theorem correct_white (N p : ℕ)
    (h : ∀ s, guess N p s = Rule30.centerColumn (N+s))
    (d : ℕ) (hN : N ≤ d) (hd : 0 < d) : probe N p d = false := by
  have wall := funext h
  have bound := le_pow d
  have ht : N+(2^d-N) = 2^d := by omega
  have hx : ((2^d-d : ℕ) : ℤ) = ((2^d : ℕ) : ℤ)-(d : ℤ) := by omega
  rw [probe, wall, canonical_restart, ht, hx, singleton_dyadic_white d hd]

theorem root_iff_black_dyadic_probe :
    (type_of% @Rule30.centerColumn_not_eventually_periodic) ↔
    ∀ p : ℕ, 0 < p → ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧ 0 < d ∧ probe N p d = true := by
  classical
  constructor
  · intro root p hp N
    have ex : ∃ s, guess N p s ≠ Rule30.centerColumn (N+s) := by
      by_contra! all
      exact root ⟨p,hp,N,(clock_iff_samples N p).mpr all⟩
    let s := Nat.find ex
    have bad := Nat.find_spec ex
    have prev : ∀ u < s, guess N p u = Rule30.centerColumn (N+u) := by
      intro u hu
      exact not_not.mp (Nat.find_min ex hu)
    have hs : 0 < s := by
      by_contra! hz
      have he : Nat.find ex = 0 := by change s = 0; omega
      rw [he] at bad
      simp [guess] at bad
    exact ⟨N+s,by omega,by omega,first_error_black N p s prev bad⟩
  · rintro probes ⟨p,hp,N,per⟩
    obtain ⟨d,hN,hd,black⟩ := probes p hp N
    rw [correct_white N p ((clock_iff_samples N p).mp per) d hN hd] at black
    contradiction

end W51.DyadicDetector

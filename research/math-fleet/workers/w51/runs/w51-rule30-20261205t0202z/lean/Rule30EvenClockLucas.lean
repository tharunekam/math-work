import Rule30EvenClockPair

/-! Exact characteristic-to-Lucas transport on the canonical singleton.
These identities use every actual cell on a ray, not a truncation of a
simulated period. -/

namespace W51.EvenClockPair
open W51.WestClockPivots

/-- XOR of a consecutive window. -/
def xorRange (f : ℕ → Bool) (s : ℕ) : ℕ → Bool
  | 0 => false
  | n+1 => xor (xorRange f s n) (f (s+n))

private theorem xor_assoc_local (a b c : Bool) :
    xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xorRange_add (f : ℕ → Bool) (s a b : ℕ) :
    xorRange f s (a+b) = xor (xorRange f s a) (xorRange f (s+a) b) := by
  induction b with
  | zero =>
    change xorRange f s a = xor (xorRange f s a) false
    generalize xorRange f s a = c
    cases c <;> rfl
  | succ b ih =>
    change xor (xorRange f s (a+b)) (f (s+(a+b))) =
      xor (xorRange f s a) (xor (xorRange f (s+a) b) (f (s+a+b)))
    rw [ih, Nat.add_assoc s a b, xor_assoc_local]

/-- Iterated forward Boolean difference, with addition in F₂. -/
def delta (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => f s
  | n+1, s => xor (delta f n s) (delta f n (s+1))

theorem delta_add (f : ℕ → Bool) (a b s : ℕ) :
    delta f (a+b) s = delta (delta f a) b s := by
  induction b generalizing s with
  | zero => rfl
  | succ b ih =>
    change xor (delta f (a+b) s) (delta f (a+b) (s+1)) =
      xor (delta (delta f a) b s) (delta (delta f a) b (s+1))
    rw [ih, ih]

private theorem xor_cancel_middle (a b c : Bool) :
    xor (xor a b) (xor b c) = xor a c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Frobenius for the forward difference operator. -/
theorem delta_pow2 (f : ℕ → Bool) (h s : ℕ) :
    delta f (2^h) s = xor (f s) (f (s+2^h)) := by
  induction h generalizing f s with
  | zero => rfl
  | succ h ih =>
    rw [show 2^(h+1) = 2^h+2^h by rw [Nat.pow_succ]; omega,
      delta_add, ih, ih, ih, xor_cancel_middle, Nat.add_assoc]

/-- All binomial coefficients in the row 2^h-1 are odd, in the form
needed for an actual moving-right ray. -/
theorem delta_full_window (f : ℕ → Bool) (h s : ℕ) :
    delta f (2^h-1) s = xorRange f s (2^h) := by
  induction h generalizing s with
  | zero =>
    change f s = xor false (f (s+0))
    cases f s <;> rfl
  | succ h ih =>
    have pos : 0 < 2^h := by positivity
    rw [show 2^(h+1)-1 = (2^h-1)+2^h by rw [Nat.pow_succ]; omega,
      delta_add, delta_pow2, ih, ih,
      show 2^(h+1) = 2^h+2^h by rw [Nat.pow_succ]; omega, xorRange_add]

/-- Complementing the input leaves every positive order difference unchanged. -/
theorem delta_not (f : ℕ → Bool) (n s : ℕ) :
    delta (fun t => !(f t)) (n+1) s = delta f (n+1) s := by
  induction n generalizing s with
  | zero =>
    change xor (!(f s)) (!(f (s+1))) = xor (f s) (f (s+1))
    cases f s <;> cases f (s+1) <;> rfl
  | succ n ih =>
    change xor (delta (fun t => !(f t)) (n+1) s)
        (delta (fun t => !(f t)) (n+1) (s+1)) =
      xor (delta f (n+1) s) (delta f (n+1) (s+1))
    rw [ih, ih]

/-- Actual right-moving diagonal at fixed absolute depth. -/
def rightTrace (d : ℤ) (t : ℕ) : Bool :=
  Rule30.state t ((t : ℤ)-d)

/-- The characteristic in the earlier sensitivity theorem is a
consecutive segment of a single genuine moving-right diagonal. -/
theorem singleton_ray (A : ℤ) (N t m : ℕ) :
    whiteParity (singleton A N) t m =
      xorRange (fun s => !(rightTrace ((N : ℤ)-A+2*(t : ℤ)-2) s)) (N+t) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have same : singleton A N (t+m) (2*m+2) =
        rightTrace ((N : ℤ)-A+2*(t : ℤ)-2) (N+t+m) := by
      unfold W51.WestClockPivots.singleton rightTrace
      rw [show N+(t+m)=N+t+m by omega]
      congr 1
      omega
    rw [whiteParity, xorRange, ih, same]

/-- At any positive dyadic ray length, the erasure criterion is
exactly a high-order Boolean difference of the actual right trace. -/
theorem singleton_dyadic_ray (A : ℤ) (N t h : ℕ) (positive : 0<h) :
    whiteParity (singleton A N) t (2^h) =
      delta (rightTrace ((N : ℤ)-A+2*(t : ℤ)-2)) (2^h-1) (N+t) := by
  rw [singleton_ray, ← delta_full_window]
  have two : 2 ≤ 2^h := by
    have hp : 2^1 ≤ 2^h := Nat.pow_le_pow_right (by decide) (by omega)
    exact hp
  have eq : 2^h-1 = (2^h-2)+1 := by omega
  rw [eq, delta_not]

/-- If a finite moving-left collar has an eventual common period,
any ray erasure contained in that collar persists at every
nonnegative multiple of the common period. -/
theorem parity_periodic (x : Rows) (B P s m : ℕ) (late : B ≤ s)
    (per : ∀ t, B ≤ t → ∀ j, j ≤ 2*m → x (t+P) j=x t j) :
    ∀ k, whiteParity x (s+P*k) m = whiteParity x s m := by
  have once (a : ℕ) (ha : B ≤ a) : ∀ h : ℕ, h ≤ m →
      whiteParity x (a+P) h = whiteParity x a h := by
    intro h
    induction h with
    | zero => intro _; rfl
    | succ h ih =>
      intro hh
      change xor (whiteParity x (a+P) h) (!(x (a+P+h) (2*h+2))) =
        xor (whiteParity x a h) (!(x (a+h) (2*h+2)))
      rw [ih (by omega),
        show a+P+h = a+h+P by omega,
        per (a+h) (by omega) (2*h+2) (by omega)]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, once (s+P*k) (by omega) m (Nat.le_refl _), ih]

/-- Simultaneous erasure on a dyadic length ray transports to
all arithmetic returns of the true moving-west collar, in absolute
right-diagonal coordinates. -/
theorem singleton_cofinal_dyadic (A : ℤ) (B P T Q h : ℕ)
    (positive : 0<h) (late : B ≤ T)
    (per : ∀ t, B ≤ t → ∀ j, j ≤ 2*2^h →
      singleton A 0 (t+P) j = singleton A 0 t j)
    (erase : whiteParity (singleton A 0) T (2^h) = false)
    (eraseShift : whiteParity (singleton A 0) (T+Q) (2^h) = false) :
    ∀ k,
      delta (rightTrace (2*((T+P*k : ℕ) : ℤ)-A-2)) (2^h-1) (T+P*k) = false ∧
      delta (rightTrace (2*((T+Q+P*k : ℕ) : ℤ)-A-2)) (2^h-1) (T+Q+P*k) = false := by
  intro k
  have first := parity_periodic (singleton A 0) B P T (2^h) late per k
  have second := parity_periodic (singleton A 0) B P (T+Q) (2^h) (by omega) per k
  rw [erase] at first
  rw [eraseShift] at second
  rw [singleton_dyadic_ray A 0 _ h positive] at first second
  have aligned (z : ℕ) : ((0 : ℕ) : ℤ)-A+2*(z : ℤ)-2 = 2*(z : ℤ)-A-2 := by omega
  rw [aligned] at first second
  simpa only [Nat.zero_add] using And.intro first second

end W51.EvenClockPair

namespace A101406

/-- Natural coordinates, reduced after each Gaussian multiplication. -/
def value (N : ℕ) (u : ℕ × ℕ) : Quad N := ⟨(u.1 : ZMod N), (u.2 : ZMod N)⟩

def times (N : ℕ) (u v : ℕ × ℕ) : ℕ × ℕ :=
  ((u.1 * v.1 + N - (u.2 * v.2) % N) % N,
   (u.1 * v.2 + u.2 * v.1) % N)

theorem value_times (N : ℕ) (hN : 0 < N) (u v : ℕ × ℕ) :
    value N (times N u v) = value N u * value N v := by
  have hlt := Nat.mod_lt (u.2 * v.2) hN
  have hle : (u.2 * v.2) % N ≤ u.1 * v.1 + N := by omega
  ext <;> simp [value, times, ZMod.natCast_mod, Nat.cast_sub hle]
  ring

theorem value_one (N : ℕ) : value N (1, 0) = 1 := by
  ext <;> simp [value, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Normalize a residue before it is reused in the binary powering loop. -/
def forceNat {α : Type} (a : ℕ) (f : ℕ → α) : α :=
  match a with
  | 0 => f 0
  | a + 1 => f (a + 1)

theorem forceNat_eq {α : Type} (a : ℕ) (f : ℕ → α) : forceNat a f = f a := by
  cases a <;> rfl

def forcePair {α : Type} (u : ℕ × ℕ) (f : ℕ × ℕ → α) : α :=
  forceNat u.1 fun a => forceNat u.2 fun b => f (a, b)

theorem forcePair_eq {α : Type} (u : ℕ × ℕ) (f : ℕ × ℕ → α) : forcePair u f = f u := by
  simp only [forcePair, forceNat_eq]

/-- Binary exponentiation with accumulator u, running base v and remaining exponent e. -/
def powerLoop (N : ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, u, _ => u
  | bits + 1, e, u, v =>
    forceNat (e / 2) fun half =>
      forcePair (times N v v) fun square =>
        if e % 2 = 0 then powerLoop N bits half u square
        else forcePair (times N u v) fun uv => powerLoop N bits half uv square

theorem powerLoop_spec (N : ℕ) (hN : 0 < N) (bits e : ℕ) (u v : ℕ × ℕ)
    (hb : e < 2 ^ bits) :
    value N (powerLoop N bits e u v) = value N u * value N v ^ e := by
  induction bits generalizing e u v with
  | zero =>
    have he : e = 0 := by simpa using hb
    simp [powerLoop, he]
  | succ bits ih =>
    have hhalf : e / 2 < 2 ^ bits := by rw [pow_succ] at hb; omega
    simp only [powerLoop, forceNat_eq, forcePair_eq]
    split
    next h =>
      have he : 2 * (e / 2) = e := by omega
      rw [ih _ _ _ hhalf, value_times N hN, ← pow_two, ← pow_mul, he]
    next h =>
      have he : 2 * (e / 2) + 1 = e := by omega
      rw [ih _ _ _ hhalf, value_times N hN, value_times N hN, ← pow_two, ← pow_mul]
      calc
        _ = value N u * (value N v) ^ (2 * (e / 2) + 1) := by rw [pow_succ]; ac_rfl
        _ = _ := by rw [he]

def natNorm (N : ℕ) (v : ℕ × ℕ) : ℕ := (v.1 ^ 2 + v.2 ^ 2) % N

theorem natNorm_spec (N : ℕ) (v : ℕ × ℕ) :
    (natNorm N v : ZMod N) = (value N v).norm := by
  simp [natNorm, ZMod.natCast_mod, value, QuadraticAlgebra.norm_def, pow_two]

def deltaNorm (N : ℕ) (v : ℕ × ℕ) : ℕ := ((v.1 + N - 1) ^ 2 + v.2 ^ 2) % N

theorem deltaNorm_spec (N : ℕ) (hN : 0 < N) (v : ℕ × ℕ) :
    ((value N v - 1).norm).val = deltaNorm N v := by
  have h : (deltaNorm N v : ZMod N) = (value N v - 1).norm := by
    simp [deltaNorm, ZMod.natCast_mod, value, QuadraticAlgebra.norm_def,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, Nat.cast_sub (by omega : 1 ≤ v.1 + N),
      pow_two]
  rw [← h, ZMod.val_natCast]
  exact Nat.mod_mod _ _

/-- The first power checks the proper quotient of the order, then the small kth power
completes the order check. Both loops use the explicit bit bounds tested here. -/
def checkGaussian (k n bitsK bitsY : ℕ) (v : ℕ × ℕ) : Bool :=
  forceNat (k ^ n) fun x =>
    forceNat (x * (x - 1) - 1) fun N =>
      forceNat (x / k) fun y =>
        decide (0 < n ∧ 3 ≤ x ∧ 0 < N ∧ N + 1 = x * (x - 1) ∧
          y * k = x ∧ y < 2 ^ bitsY ∧ k < 2 ^ bitsK ∧ natNorm N v = 1) &&
        forcePair (powerLoop N bitsY y (1, 0) v) fun w =>
          decide (Nat.gcd N (deltaNorm N w) = 1 ∧ powerLoop N bitsK k (1, 0) w = (1, 0))

theorem rowFromCheck (k n bitsK bitsY : ℕ) (v : ℕ × ℕ) (hk : k.Prime)
    (h : checkGaussian k n bitsK bitsY v = true) :
    ∃ t : ℕ, (t ^ n * (t ^ n - 1) - 1).Prime := by
  let x := k ^ n
  let N := x * (x - 1) - 1
  let y := x / k
  let w := powerLoop N bitsY y (1, 0) v
  simp only [checkGaussian, forceNat_eq, forcePair_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  change (0 < n ∧ 3 ≤ x ∧ 0 < N ∧ N + 1 = x * (x - 1) ∧ y * k = x ∧
    y < 2 ^ bitsY ∧ k < 2 ^ bitsK ∧ natNorm N v = 1) ∧
    Nat.gcd N (deltaNorm N w) = 1 ∧ powerLoop N bitsK k (1, 0) w = (1, 0) at h
  obtain ⟨⟨hn, hx3, hNpos, hN, hyk, hybits, hkbits, hnv⟩, hg, hfull⟩ := h
  have hy : value N w = value N v ^ y := by
    simpa only [w, value_one, one_mul] using powerLoop_spec N hNpos bitsY y (1, 0) v hybits
  have hkpow : value N w ^ k = 1 := by
    have hh := powerLoop_spec N hNpos bitsK k (1, 0) w hkbits
    rw [hfull, value_one, one_mul] at hh
    exact hh.symm
  refine ⟨k, prime_of_gaussian k n x N hk hn rfl hx3 hN (value N v) ?_ ?_ ?_⟩
  · rw [← natNorm_spec, hnv, Nat.cast_one]
  · rw [← hyk, pow_mul, ← hy, hkpow]
  · change Nat.gcd N ((value N v ^ y - 1).norm.val) = 1
    rw [← hy, deltaNorm_spec N hNpos]
    exact hg


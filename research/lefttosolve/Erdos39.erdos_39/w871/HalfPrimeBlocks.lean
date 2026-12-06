import PrimeBlocks

/-!
# Quadratic rulers with bounded within-block residue spread

The stride `M` can differ from the prime modulus `p`. The residue interval
can differ between blocks. Within any one block its width is bounded by `w`.
-/

namespace SidonHalfPrimeBlocks

def residue (p i : ℕ) : ℕ := i ^ 2 % p

def mark (p M i : ℕ) : ℕ := M * i + residue p i

def InWindow (p start width i : ℕ) : Prop :=
  start ≤ residue p i ∧ residue p i ≤ start + width

/-- Every positive index step between marks in the same window has size at least `M-w`. -/
theorem windowSpacing {p M w L x y : ℕ} (hw : w ≤ M) (hxy : y < x)
    (hx : InWindow p L w x) (hy : InWindow p L w y) :
    mark p M y + (M - w) ≤ mark p M x := by
  obtain ⟨_, upper⟩ := hy
  obtain ⟨lower, _⟩ := hx
  have h := Nat.mul_le_mul_left M (show y + 1 ≤ x by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  unfold mark
  omega

private theorem highDigit {base x y a b : ℕ} (ha : a < base) (hb : b < base)
    (he : base * x + a = base * y + b) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have hle := Nat.mul_le_mul_left base (show x + 1 ≤ y by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle
    omega
  · exact h
  · have hle := Nat.mul_le_mul_left base (show y + 1 ≤ x by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle
    omega

/-- Positive differences from two possibly different residue windows determine
both indices, provided twice the common width is smaller than the stride. -/
theorem positiveDifference {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {M w L R x y u v : ℕ} (hw : 2 * w < M)
    (hx : x < p) (hy : y < p) (hu : u < p) (hv : v < p) (hxy : y < x) (huv : v < u)
    (wx : InWindow p L w x) (wy : InWindow p L w y)
    (wu : InWindow p R w u) (wv : InWindow p R w v)
    (he : mark p M x - mark p M y = mark p M u - mark p M v) : x = u ∧ y = v := by
  have hs₁ := windowSpacing (M := M) (by omega : w ≤ M) hxy wx wy
  have hs₂ := windowSpacing (M := M) (by omega : w ≤ M) huv wu wv
  have he' : mark p M x + mark p M v = mark p M u + mark p M y := by omega
  have expand (a b : ℕ) : M * (a + b) + (residue p a + residue p b) =
      mark p M a + mark p M b := by unfold mark; ring
  have raw := (expand x v).trans (he'.trans (expand u y).symm)
  obtain ⟨xlo, xhi⟩ := wx
  obtain ⟨ylo, yhi⟩ := wy
  obtain ⟨ulo, uhi⟩ := wu
  obtain ⟨vlo, vhi⟩ := wv
  have small₁ : (residue p x - L) + (residue p v - R) < M := by omega
  have small₂ : (residue p u - R) + (residue p y - L) < M := by omega
  have normalized : M * (x + v) + ((residue p x - L) + (residue p v - R)) =
      M * (u + y) + ((residue p u - R) + (residue p y - L)) := by omega
  have indices := highDigit small₁ small₂ normalized
  rw [indices] at raw
  have lows : residue p x + residue p v = residue p u + residue p y := by omega
  have expandPrime (a b : ℕ) : SidonPrimeBlocks.encode p a + SidonPrimeBlocks.encode p b =
      2 * p * (a + b) + (residue p a + residue p b) := by
    unfold SidonPrimeBlocks.encode residue
    ring
  have primeEq : SidonPrimeBlocks.encode p x + SidonPrimeBlocks.encode p v =
      SidonPrimeBlocks.encode p u + SidonPrimeBlocks.encode p y := by
    rw [expandPrime x v, expandPrime u y, indices, lows]
  rcases SidonPrimeBlocks.equalSums hp hx hv hu hy primeEq with h | h
  · exact ⟨h.1, h.2.symm⟩
  · have hbad := h.1
    omega

/-- An index step in the first quarter cannot wrap when both residues lie in
one window of width `w`, `2*w < p`, and the quadratic increment is at most `w`. -/
theorem quarterSpacing {p M L w i : ℕ} (hw : 2 * w < p) (hi : 2 * i + 1 ≤ w)
    (wa : InWindow p L w i) (wb : InWindow p L w (i + 1)) :
    mark p M i + M ≤ mark p M (i + 1) := by
  have hp : 0 < p := by omega
  have ha : residue p i < p := Nat.mod_lt _ hp
  have step : residue p (i + 1) = (residue p i + (2 * i + 1)) % p := by
    unfold residue
    rw [show (i + 1) ^ 2 = i ^ 2 + (2 * i + 1) by ring, Nat.mod_add_mod]
  have nowrap : residue p i + (2 * i + 1) < p := by
    by_contra hn
    have hge : p ≤ residue p i + (2 * i + 1) := by omega
    have hlt : residue p i + (2 * i + 1) - p < p := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt] at step
    obtain ⟨_, upper⟩ := wa
    obtain ⟨lower, _⟩ := wb
    omega
  rw [Nat.mod_eq_of_lt nowrap] at step
  unfold mark
  rw [Nat.mul_add, Nat.mul_one, step]
  omega

end SidonHalfPrimeBlocks

import DiagonalCover

/-! Two fresh primes cover the complementary halves of a rank-two lattice. -/

namespace Erdos203Work.ShearedLattice
 
set_option maxRecDepth 30000
set_option exponentiation.threshold 10000
set_option maxHeartbeats 0

private theorem row {p z m u l d : ℕ}
    (period : 3 ^ 4440 ≡ 1 [MOD p])
    (direction : 2 ^ 37 * 3 ^ 444 ≡ 1 [MOD p])
    (mult : m ≡ z [MOD p])
    (base : p ∣ 2 * 3 ^ (7+d) * z + 1)
    (hl : l ≡ 7+444*u+d [MOD 4440]) :
    p ∣ 2 ^ (1+37*u) * 3 ^ l * m + 1 := by
  have ht := power_mod_period period l
  rw [show l % 4440 = (7+444*u+d) % 4440 from hl] at ht
  have hp := ht.trans (power_mod_period period (7+444*u+d)).symm
  have h0 := (((Nat.ModEq.refl (2^(1+37*u))).mul hp).mul mult).add_right 1
  have eq : 2 ^ (1+37*u) * 3 ^ (7+444*u+d) * z + 1 =
      (2 * 3 ^ (7+d) * z) * (2 ^ 37 * 3 ^ 444) ^ u + 1 := by
    simp only [pow_add, pow_mul, mul_pow, pow_one]
    ring
  rw [eq] at h0
  have h1 := ((direction.pow u).mul_left (2 * 3 ^ (7+d) * z)).add_right 1
  have hx := h0.trans h1
  simp only [one_pow, mul_one] at hx
  exact (Nat.ModEq.dvd_iff hx (dvd_refl _)).2 base

/-- The congruence on the second exponent covers every natural point of the coset,
including points whose second lattice coordinate is negative. -/
theorem protected_lattice (A m : ℕ) (hma : m ≡ 601 [MOD 1481])
    (hmb : m ≡ 882 [MOD 1777]) (ha : 1481 ∣ A) (hb : 1777 ∣ A)
    (hm : 1777 ≤ m) (u l : ℕ) (hl : l ≡ 7+444*u [MOD 2220]) :
    Protected A m (2 ^ (1+37*u) * 3 ^ l) := by
  have hc : l ≡ 7+444*u+0 [MOD 4440] ∨ l ≡ 7+444*u+2220 [MOD 4440] := by
    change l % 2220 = (7+444*u) % 2220 at hl
    change l % 4440 = _ ∨ l % 4440 = _
    omega
  rcases hc with h | h
  · exact ⟨1481, by decide, by omega, ha, row (z := 601) (d := 0) (by decide) (by decide)
      hma (by decide) h⟩
  · exact ⟨1777, by decide, hm, hb, row (z := 882) (d := 2220) (by decide) (by decide)
      hmb (by decide) h⟩

end Erdos203Work.ShearedLattice

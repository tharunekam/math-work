import Init

namespace MathFleet.W104.Mersenne

/-- The inverse exponent is the run missing its top bit, doubled. -/
theorem double_last_run {n k : Nat} (h : k + 1 = n) :
    2 * (2 ^ k - 1) = 2 ^ n - 2 := by
  subst n
  rw [Nat.mul_sub, Nat.mul_one, Nat.pow_succ, Nat.mul_comm 2]

/-- Negating a nonempty proper run modulo the group order gives its
complementary run, rotated through the initial run length. -/
theorem rotate_complement {n k : Nat} (h : k ≤ n) :
    2 ^ k * (2 ^ (n - k) - 1) = 2 ^ n - 2 ^ k := by
  rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_comm k (n - k), Nat.sub_add_cancel h]

#print axioms double_last_run
#print axioms rotate_complement
end MathFleet.W104.Mersenne

namespace MathFleet.W104.Mersenne

private theorem gcd_residue (x m : Nat) : Nat.gcd (x % m) m = Nat.gcd x m :=
  (Nat.gcd_rec m x).symm.trans (Nat.gcd_comm m x)

/-- A binary rotation and a rotated inverse preserve being a unit. -/
theorem unit_iff_of_run_symmetry {m d r j : Nat} (htwo : Nat.Coprime 2 m)
    (rot : d = (2 ^ j * r) % m ∨ (d * r) % m = 2 ^ j) :
    Nat.Coprime d m ↔ Nat.Coprime r m := by
  have hp : Nat.Coprime (2 ^ j) m := htwo.pow_left j
  rcases rot with h | h
  · rw [h]
    change Nat.gcd _ _ = 1 ↔ _
    rw [gcd_residue]
    exact ⟨fun hc => (Nat.coprime_mul_iff_left.mp hc).2,
      fun hc => Nat.coprime_mul_iff_left.mpr ⟨hp, hc⟩⟩
  · have hg := gcd_residue (d * r) m
    rw [h] at hg
    have hh := Nat.coprime_mul_iff_left.mp (show Nat.Coprime (d * r) m from hg.symm.trans hp)
    exact ⟨fun _ => hh.2, fun _ => hh.1⟩

/-- Pointwise numerical classification from the linear endpoint, the ordinary
inverse endpoint, rotation invariance and the six-input interior estimate. -/
theorem registered_run_from_bounds {n k d j : Nat} (u : Nat → Nat)
    (hk : 1 ≤ k) (hkn : k < n)
    (htwo : Nat.Coprime 2 (2 ^ n - 1)) (hthree : 3 ∣ 2 ^ n - 1)
    (huone : u 1 = 2 ^ n)
    (hinv : Nat.Coprime (2 ^ n - 2) (2 ^ n - 1) ∧ u (2 ^ n - 2) = 4)
    (hdbl : u (2 * (2 ^ k - 1)) = u (2 ^ k - 1))
    (hsym : u d = u (2 ^ k - 1))
    (rot : d = (2 ^ j * (2 ^ k - 1)) % (2 ^ n - 1) ∨
      (d * (2 ^ k - 1)) % (2 ^ n - 1) = 2 ^ j)
    (hsix : 3 ≤ k → k + 2 ≤ n → 6 ≤ u (2 ^ k - 1)) :
    (Nat.Coprime d (2 ^ n - 1) ∧ u d = 4) ↔ k + 1 = n := by
  rw [unit_iff_of_run_symmetry htwo rot, hsym]
  constructor
  · rintro ⟨hc, hu⟩
    by_cases last : k + 1 = n
    · exact last
    by_cases one : k = 1
    · subst k
      change u 1 = 4 at hu
      have hh : (2 : Nat)^n = 2^2 := huone.symm.trans hu
      exact ((Nat.pow_right_inj (by decide : 1 < 2)).mp hh).symm
    by_cases two : k = 2
    · subst k
      change Nat.gcd 3 (2 ^ n - 1) = 1 at hc
      have hdvd := Nat.dvd_gcd (Nat.dvd_refl 3) hthree
      rw [hc] at hdvd
      exact False.elim ((by decide : ¬ 3 ∣ 1) hdvd)
    have k2 : 2 ≤ k := Nat.lt_of_le_of_ne hk (Ne.symm one)
    have k3 : 3 ≤ k := Nat.lt_of_le_of_ne k2 (Ne.symm two)
    have kn : k + 2 ≤ n := Nat.lt_of_le_of_ne hkn last
    have h := hsix k3 kn
    rw [hu] at h
    exact False.elim ((by decide : ¬ (6 : Nat) ≤ 4) h)
  · intro last
    rw [← double_last_run last] at hinv
    exact ⟨(Nat.coprime_mul_iff_left.mp hinv.1).2, hdbl.symm.trans hinv.2⟩

#print axioms unit_iff_of_run_symmetry
#print axioms registered_run_from_bounds
end MathFleet.W104.Mersenne

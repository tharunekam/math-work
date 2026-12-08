import lemmas.PrimitiveBinaryNorm
import lemmas.PrimitiveFinite

namespace RestrictedSquares

/-- The two distinguished roots of a representation with the prescribed prime supports. -/
def RootPair (n u v : Nat) : Prop :=
  ∃ a b c d x y : Nat, u = 2 ^ a * 3 ^ b ∧ v = 2 ^ c * 5 ^ d ∧
    n = u ^ 2 + v ^ 2 + x ^ 2 + y ^ 2

private def listed (u v : Nat) : Prop :=
  (u = 18 ∧ v = 3125) ∨ (u = 27 ∧ v = 3125) ∨
  (u = 81 ∧ v = 250) ∨ (u = 162 ∧ v = 3125)

private instance (u v : Nat) : Decidable (listed u v) := by unfold listed; infer_instance

private def obstructions : List (Nat × Nat) :=
  [(3,0),(3,1),(3,3),(7,0),(11,0),(19,0),(23,0),(31,0),
   (43,0),(79,0),(107,0),(131,0),(163,0),(179,0)]

/-- Each pair (p,k) rules out valuation exactly 2k+1. -/
private def passes (r : Nat) : Prop :=
  r % 8 ∈ ([0,1,2,4,5] : List Nat) ∧ ∀ t ∈ obstructions,
    r % (t.1 ^ (2 * t.2 + 1)) = 0 → r % (t.1 ^ (2 * t.2 + 2)) = 0

private instance (r : Nat) : Decidable (passes r) := by unfold passes; infer_instance

private def squareMask (p : Nat) : Nat :=
  (List.range p).foldl (fun mask i => mask ||| (1 <<< (i^2 % p))) 0

set_option maxRecDepth 5000 in
private theorem sum_squares_passes (x y : Nat) : passes (x ^ 2 + y ^ 2) := by
  constructor
  · have table : ∀ a b : Fin 8, ((a.val ^ 2 + b.val ^ 2) % 8) ∈
        ([0,1,2,4,5] : List Nat) := by decide +kernel
    have h := table ⟨x % 8, Nat.mod_lt _ (by decide)⟩ ⟨y % 8, Nat.mod_lt _ (by decide)⟩
    have modsum (a b : Nat) : (a ^ 2 + b ^ 2) % 8 =
        ((a % 8) ^ 2 + (b % 8) ^ 2) % 8 := by
      rw [Nat.add_mod, Nat.pow_mod a, Nat.pow_mod b, ← Nat.add_mod]
    rw [modsum]
    exact h
  · intro t ht hd
    have cert : ∀ s ∈ obstructions,
        1 < s.1 ∧ SunPrimitiveFinite.validMask s.1 (squareMask s.1) = true := by decide +kernel
    obtain ⟨hp, mask⟩ := cert t ht
    exact Nat.mod_eq_zero_of_dvd (PrimitiveSelector.binaryNormEvenStep hp
      (fun a b h => SunPrimitiveFinite.dvd_coords mask (Nat.mod_eq_zero_of_dvd h))
      t.2 x y (Nat.dvd_of_mod_eq_zero hd))

private theorem rootBound {u : Nat} (hu : u ^ 2 ≤ 9990895) : u ≤ 3160 := by
  apply Decidable.byContradiction
  intro hn
  have large : 3161 ≤ u := by omega
  have square := Nat.pow_le_pow_left large 2
  omega

private def leftRoots : List Nat := [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 32, 36, 48, 54, 64, 72, 81, 96, 108, 128, 144, 162, 192, 216, 243, 256, 288, 324, 384, 432, 486, 512, 576, 648, 729, 768, 864, 972, 1024, 1152, 1296, 1458, 1536, 1728, 1944, 2048, 2187, 2304, 2592, 2916, 3072]
private def rightRoots : List Nat := [1, 2, 4, 5, 8, 10, 16, 20, 25, 32, 40, 50, 64, 80, 100, 125, 128, 160, 200, 250, 256, 320, 400, 500, 512, 625, 640, 800, 1000, 1024, 1250, 1280, 1600, 2000, 2048, 2500, 2560, 3125]

private theorem exponent_bound {p e k : Nat} (hp : 0 < p) (hf : 3160 < p ^ k)
    (he : p ^ e ≤ 3160) : e < k := by
  apply Decidable.byContradiction
  intro hnot
  have h : k ≤ e := by omega
  have := Nat.pow_le_pow_right hp h
  omega

set_option maxRecDepth 3000 in
set_option maxHeartbeats 4000000 in
private theorem coverage (u v : Nat) (hu : u ∈ leftRoots) (hv : v ∈ rightRoots)
    (hbound : u^2 + v^2 ≤ 9990895) (hpass : passes (9990895 - (u^2 + v^2))) :
    listed u v := by
  have table : ∀ i ∈ leftRoots, ∀ j ∈ rightRoots, i ^ 2 + j ^ 2 ≤ 9990895 →
      passes (9990895 - (i ^ 2 + j ^ 2)) → listed i j := by decide +kernel
  exact table u hu v hv hbound hpass

/-- Exactly four ordered pairs of distinguished roots occur at 9,990,895. -/
theorem rootPair_9990895_iff (u v : Nat) :
    RootPair 9990895 u v ↔ (u = 18 ∧ v = 3125) ∨ (u = 27 ∧ v = 3125) ∨
      (u = 81 ∧ v = 250) ∨ (u = 162 ∧ v = 3125) := by
  constructor
  · rintro ⟨a, b, c, d, x, y, hu, hv, eqn⟩
    subst u
    subst v
    let u := 2 ^ a * 3 ^ b
    let v := 2 ^ c * 5 ^ d
    change 9990895 = u^2 + v^2 + x^2 + y^2 at eqn
    have boundU : u ≤ 3160 := rootBound (by omega)
    have boundV : v ≤ 3160 := rootBound (by omega)
    have al : a < 12 := exponent_bound (p := 2) (by decide) (by decide)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 3))) boundU)
    have bl : b < 8 := exponent_bound (p := 3) (by decide) (by decide)
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))) boundU)
    have cl : c < 12 := exponent_bound (p := 2) (by decide) (by decide)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 5))) boundV)
    have dl : d < 6 := exponent_bound (p := 5) (by decide) (by decide)
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))) boundV)
    have left : ∀ i : Fin 12, ∀ j : Fin 8, 2 ^ i.val * 3 ^ j.val ≤ 3160 →
        2 ^ i.val * 3 ^ j.val ∈ leftRoots := by decide +kernel
    have right : ∀ i : Fin 12, ∀ j : Fin 6, 2 ^ i.val * 5 ^ j.val ≤ 3160 →
        2 ^ i.val * 5 ^ j.val ∈ rightRoots := by decide +kernel
    have remainder : 9990895 - (u ^ 2 + v ^ 2) = x ^ 2 + y ^ 2 := by omega
    exact coverage u v (left ⟨a, al⟩ ⟨b, bl⟩ boundU) (right ⟨c, cl⟩ ⟨d, dl⟩ boundV)
      (by omega) (by rw [remainder]; exact sum_squares_passes x y)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1, 2, 0, 5, 189, 435, by decide, by decide, by decide⟩
    · exact ⟨0, 3, 0, 5, 246, 405, by decide, by decide, by decide⟩
    · exact ⟨0, 4, 1, 3, 135, 3147, by decide, by decide, by decide⟩
    · exact ⟨1, 4, 0, 5, 99, 435, by decide, by decide, by decide⟩

end RestrictedSquares

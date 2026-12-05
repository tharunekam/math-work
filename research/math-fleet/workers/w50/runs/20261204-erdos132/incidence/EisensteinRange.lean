import EisensteinRare

namespace Erdos132.EisensteinRare

open Finset Erdos132.PlanarGram Erdos132.EisensteinTernary
open OMA.S_erdos_132 (rareDistances)

/-- A scaled geometric realization of an Eisenstein lattice has the
ternary bound for its Euclidean distances. -/
theorem scaled_bound (A : Finset Plane) (site : Plane → Site) (scale : ℝ)
    (positive : 0 < scale)
    (metric : ∀ x ∈ A, ∀ y ∈ A, ((normSq (site x) (site y) : Int) : ℝ) =
      scale*(dist x y)^2)
    (bad : Finset Nat) (missing : Nat → List Int → Int)
    (range : ∀ k g, 0 ≤ missing k g ∧ missing k g < 3)
    (omits : ∀ k ∉ bad, ∀ x ∈ A, tritAt k (site x) ≠ missing k (address k (site x))) :
    A.card ≤ 3 ^ bad.card * 2 ^ (rareDistances A).card := by
  apply card_le_of_missing_trits A site (fun d => ⌊scale*d^2⌋) ?_ ?_ bad missing range omits
  · intro x hx y hy ne hz
    have h := metric x hx y hy
    rw [hz,Int.cast_zero] at h
    exact (mul_pos positive (sq_pos_of_pos (dist_pos.mpr ne))).ne' h.symm
  · intro x hx y hy
    rw [← metric x hx y hy, Int.floor_intCast]

theorem many_rare_at_threshold {n r b k : Nat} (count : n ≤ 3^b*2^r)
    (threshold : 3^b*2^k ≤ n) : k ≤ r := by
  have le : 2^k ≤ 2^r := Nat.le_of_mul_le_mul_left (threshold.trans count) (by positivity)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

end Erdos132.EisensteinRare

#print axioms Erdos132.EisensteinRare.scaled_bound

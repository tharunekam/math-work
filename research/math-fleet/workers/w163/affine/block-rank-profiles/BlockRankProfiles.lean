import Mathlib

namespace W163.BlockRankProfiles

theorem cheap_unique {ι : Type*} (d : ι → ℕ) (q : ℕ)
    (hpair : ∀ i j, i ≠ j → q ≤ d i + d j)
    {i j : ι} (hi : 2 * d i < q) (hj : 2 * d j < q) : i = j := by
  by_contra hn
  have h := hpair i j hn
  omega

def hit (t x : ℕ) : ℕ := if x ≤ t then 1 else 0

theorem pair_count (a b z q t : ℕ)
    (ha : z ≤ a) (hb : z ≤ b) (hs : 2 * z + q ≤ a + b) :
    hit t a + hit t b ≤ hit t z + hit (2 * t) (2 * z + q) := by
  unfold hit
  split <;> split <;> split <;> split <;> omega

theorem envelope (u t a : ℝ) (ht : 0 < t) (hu : u ≤ t)
    (hp : t * u ≤ a) : u ≤ min t (a / t) := by
  exact le_min hu ((le_div_iff₀ ht).2 (by simpa [mul_comm] using hp))

theorem sum_envelope {ι : Type*} [Fintype ι] (u a : ι → ℝ) (t : ℝ)
    (ht : 0 < t) (hu : ∀ i, u i ≤ t) (hp : ∀ i, t * u i ≤ a i) :
    (∑ i, u i) ≤ ∑ i, min t (a i / t) := by
  classical
  exact Finset.sum_le_sum (fun i _ => envelope (u i) t (a i) ht (hu i) (hp i))

theorem pair_envelope (u v w c : ℝ) (hw : 0 ≤ w)
    (hu : u ≤ w) (hv : v ≤ w) (hp : u * v ≤ w * w * c) :
    u + v ≤ w * (1 + c) := by
  have h := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  have h' : w * (u + v) ≤ w * (w * (1 + c)) := by nlinarith [h, hp]
  by_cases hz : w = 0
  · subst w
    linarith
  · have hwpos : 0 < w := lt_of_le_of_ne hw (Ne.symm hz)
    by_contra hle
    have hgap : 0 < u + v - w * (1 + c) := by linarith
    have hprod := mul_pos hwpos hgap
    nlinarith [hprod]

#print axioms cheap_unique
#print axioms pair_count
#print axioms envelope
#print axioms sum_envelope
#print axioms pair_envelope

end W163.BlockRankProfiles

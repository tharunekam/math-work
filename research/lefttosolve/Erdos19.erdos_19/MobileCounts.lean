import Mathlib

namespace Erdos19Packing

/-- In the high-rank range, the forced number of colors with a unique
    blocker exceeds either upper bound on a pairwise-intersecting family
    (a pencil or an intersecting family without a common point). -/
theorem unique_blockers_exceed_clique {n r k : ℕ}
    (hr : 3 ≤ r) (high : 2 * r * r - r ≤ n) (hk : n ≤ k) :
    max ((n - 1) / (r - 1)) (r * r - r + 1) <
      2 * k - r * ((n - r) / (r - 1)) := by
  let d := (n - r) / (r - 1)
  have hrp : 0 < r - 1 := by omega
  have hrr : 3 * r ≤ r * r := Nat.mul_le_mul_right r hr
  have hscale : 2 * r * r = 2 * (r * r) := by ring
  have high' : 2 * r * r ≤ n + r := by omega
  have nr : r ≤ n := by omega
  have divmul : d * (r - 1) ≤ n - r := Nat.div_mul_le_self _ _
  have mulpred (a : ℕ) : a * (r - 1) + a = a * r := by
    rw [← Nat.mul_succ, show (r - 1).succ = r by omega]
  have dlow : 2 * r ≤ d := by
    apply (Nat.le_div_iff_mul_le hrp).2
    have := mulpred (2 * r)
    omega
  have pencil : (n - 1) / (r - 1) = d + 1 := by
    rw [show n - 1 = (n - r) + (r - 1) by omega, Nat.add_div_right _ hrp]
  have du := mulpred d
  rw [Nat.mul_comm d r] at du
  have deg3 : 3 * d ≤ r * d := Nat.mul_le_mul_right d hr
  have submul (a : ℕ) : (r - 2) * a + 2 * a = r * a := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ r)]
  have bound := Nat.mul_le_mul_left (r - 2) dlow
  have lo := submul (2 * r)
  have hi := submul d
  have sc : r * (2 * r) = 2 * (r * r) := by ring
  change max ((n - 1) / (r - 1)) (r * r - r + 1) < 2 * k - r * d
  rw [pencil, max_lt_iff]
  constructor <;> omega

/-- Counting all groups by whether their size is two. -/
theorem pair_groups_capacity {m u k p : ℕ} (hp : p ≤ k)
    (occupied : u + 2 * p + 3 * (k - p) ≤ m) :
    3 * k + u ≤ m + p := by omega

/-- The single insertion has more than H two-member groups available. -/
theorem singleton_absorption_capacity {m n k p H : ℕ} (hk : n ≤ k) (hp : p ≤ k)
    (occupied : 1 + 2 * p + 3 * (k - p) ≤ m) (cutoff : m + H ≤ 3 * n) :
    H < p := by
  have := pair_groups_capacity hp occupied
  omega

/-- For two insertions the first pair is dissolved and at most one more
    pair becomes a triple. More than H pairs remain for both insertions. -/
theorem double_absorption_capacity {m n k p H : ℕ} (hk : n < k) (hp : p ≤ k)
    (occupied : 2 * p + 3 * (k - p) ≤ m) (cutoff : m + H ≤ 3 * n) :
    H + 3 ≤ p := by
  have hh := pair_groups_capacity (u := 0) hp (by simpa using occupied)
  omega

end Erdos19Packing

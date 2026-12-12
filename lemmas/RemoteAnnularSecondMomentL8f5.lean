import lemmas.RemoteAnnularWindowL8f5

/-!
# A lower second moment on the actual remote endpoint bins

Session `sess-20261211-2248-l8f5`.  The fixed jump is the original theorem
of W9061606; the present finite assembly supplies the annular statistic
used in the released e7c4/9c42/c022 argument.  It does not resolve that
argument's remaining isolation and weighted-statistic obligations.
-/

open scoped BigOperators

namespace Erdos1191.RemoteAnnularSecondMomentL8f5

open Finset EndpointTriangle EndpointScale
open RemoteAnnularPartitionL8f5 RemoteAnnularWindowL8f5

/-- Two-sided bounded positive original means force a linear-in-windows
lower bound for the second moment of the original remote endpoint bins.
The assertion includes zero windows, with the same fixed jump and threshold. -/
theorem remote_annular_second_moment
    (b : ℕ → ℕ) (code : Consistent b) (m M J : ℕ)
    (lower : ∀ j ≥ J, 4 ^ j ≤ m * value b (4 ^ j))
    (upper : ∀ j ≥ J, value b (4 ^ j) ≤ M * 4 ^ j) :
    ∃ w R₀ : ℕ, 0 < w ∧ J + 1 ≤ R₀ ∧
      ∀ k r n : ℕ, k ≤ r → R₀ ≤ r →
        let top := r + n * w
        let H := 4 ^ k
        let A := markPrefix b (4 ^ top)
        let I := Finset.Ico (4 ^ (r - k)) (4 ^ (top - k))
        let Z := ∑ i ∈ I,
          (A.filter (fun x => i * H < x ∧ x ≤ (i + 1) * H)).card ^ 2
        n * H ≤ 16672 * m ^ 2 * top * Z := by
  classical
  obtain ⟨w, L, hw, jumps⟩ := UniformCounts.fixed_jumps b code m M J lower upper
  refine ⟨w, max L (J + 1), hw, le_max_right _ _, ?_⟩
  intro k r n hkr hR
  let top := r + n * w
  let A := markPrefix b (4 ^ top)
  let P := 16672 * m ^ 2 * top
  have hLr : L ≤ r := (le_max_left _ _).trans hR
  have hJr : J + 1 ≤ r := (le_max_right _ _).trans hR
  have window (t : ℕ) (ht : t ∈ range n) :
      4 ^ k ≤ P * energy A (4 ^ k)
        (4 ^ (r + t * w - k)) (4 ^ (r + (t + 1) * w - k)) := by
    have htn : t + 1 ≤ n := mem_range.mp ht
    have hrj : r ≤ r + t * w := Nat.le_add_right _ _
    have hju : r + t * w ≤ r + (t + 1) * w :=
      Nat.add_le_add_left (Nat.mul_le_mul_right w (Nat.le_succ t)) r
    have hut : r + (t + 1) * w ≤ top :=
      Nat.add_le_add_left (Nat.mul_le_mul_right w htn) r
    have equation : r + (t + 1) * w = (r + t * w) + w := by ring
    have doubling : 2 * count b (r + t * w) < count b (r + (t + 1) * w) := by
      rw [equation]
      exact jumps _ (hLr.trans hrj)
    exact window_lower b code m J k (r + t * w) (r + (t + 1) * w) top
      (hkr.trans hrj) hju hut (by omega) (by omega) lower doubling
  have summed := sum_le_sum (s := range n) window
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_id] at summed
  rw [← mul_sum, sum_energy_four_pow A (4 ^ k) r w k n] at summed
  change n * 4 ^ k ≤ 16672 * m ^ 2 * (r + n * w) *
    (∑ i ∈ Ico (4 ^ (r - k)) (4 ^ (r + n * w - k)),
      ((markPrefix b (4 ^ (r + n * w))).filter
        (fun x => i * 4 ^ k < x ∧ x ≤ (i + 1) * 4 ^ k)).card ^ 2)
  exact summed

end Erdos1191.RemoteAnnularSecondMomentL8f5

#print axioms Erdos1191.RemoteAnnularSecondMomentL8f5.remote_annular_second_moment

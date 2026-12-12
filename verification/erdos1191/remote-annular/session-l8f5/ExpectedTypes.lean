import lemmas.RemoteAnnularSecondMomentL8f5

/-!
# Independent contracts for the remote-annular finite estimate

The examples restate the actual finite definitions and theorem types. The
ordered reports bind all twelve owned public exports, followed by the two
unchanged W9061606 results used in their mathematical dependency chain.
-/

open scoped BigOperators

namespace Erdos1191.RemoteAnnularExpectedTypesL8f5

open Finset EndpointTriangle EndpointScale
open RemoteAnnularPartitionL8f5 RemoteAnnularWindowL8f5 RemoteAnnularSecondMomentL8f5

example (A : Finset ℕ) (H i : ℕ) :
    binCount A H i = (A.filter (fun x => i * H < x ∧ x ≤ (i + 1) * H)).card := rfl

example (A : Finset ℕ) (H lo hi : ℕ) :
    energy A H lo hi = ∑ i ∈ Ico lo hi,
      (A.filter (fun x => i * H < x ∧ x ≤ (i + 1) * H)).card ^ 2 := rfl

example (A : Finset ℕ) (H lo hi : ℕ) (hlo : lo ≤ hi) :
    (A.filter (fun x => lo * H < x ∧ x ≤ hi * H)).card =
      ∑ i ∈ Ico lo hi, binCount A H i :=
  annulus_card_eq_sum A H lo hi hlo

example (A : Finset ℕ) (H lo hi : ℕ) (hH : 0 < H) (hlo : lo ≤ hi) :
    (A.filter (fun x => lo * H < x ∧ x ≤ hi * H)).card ^ 2 ≤
      (hi - lo) * energy A H lo hi :=
  annulus_sq_le A H lo hi hH hlo

example (A : Finset ℕ) (H lo mid hi : ℕ) (hlo : lo ≤ mid) (hhi : mid ≤ hi) :
    energy A H lo mid + energy A H mid hi = energy A H lo hi :=
  energy_consecutive A H lo mid hi hlo hhi

example (A : Finset ℕ) (H : ℕ) (f : ℕ → ℕ) (hf : Monotone f) (n : ℕ) :
    (∑ t ∈ range n, energy A H (f t) (f (t + 1))) = energy A H (f 0) (f n) :=
  sum_energy_consecutive A H f hf n

example (f : ℕ → ℕ) (hf : Monotone f) (s t : ℕ) (hst : s < t) :
    Disjoint (Ico (f s) (f (s + 1))) (Ico (f t) (f (t + 1))) :=
  index_windows_disjoint f hf hst

example (r w k : ℕ) : Monotone (fun t : ℕ => 4 ^ (r + t * w - k)) :=
  four_pow_boundaries_monotone r w k

example (A : Finset ℕ) (H r w k n : ℕ) :
    (∑ t ∈ range n, energy A H
      (4 ^ (r + t * w - k)) (4 ^ (r + (t + 1) * w - k))) =
      energy A H (4 ^ (r - k)) (4 ^ (r + n * w - k)) :=
  sum_energy_four_pow A H r w k n

example (b : ℕ → ℕ) (j u top : ℕ) (hju : j ≤ u) (hut : u ≤ top) :
    ((markPrefix b (4 ^ top)).filter (fun x => 4 ^ j < x ∧ x ≤ 4 ^ u)).card =
      count b u - count b j :=
  annulus_card b j u top hju hut

example (b : ℕ → ℕ) (code : Consistent b) (m J k j u top : ℕ)
    (hkj : k ≤ j) (hju : j ≤ u) (hut : u ≤ top) (hupos : 1 ≤ u)
    (hJ : J ≤ u - 1) (lower : ∀ q ≥ J, 4 ^ q ≤ m * value b (4 ^ q))
    (doubling : 2 * count b j < count b u) :
    4 ^ k ≤ 16672 * m ^ 2 * top * energy (markPrefix b (4 ^ top)) (4 ^ k)
      (4 ^ (j - k)) (4 ^ (u - k)) :=
  window_lower b code m J k j u top hkj hju hut hupos hJ lower doubling

example (b : ℕ → ℕ) (code : Consistent b) (m M J : ℕ)
    (lower : ∀ j ≥ J, 4 ^ j ≤ m * value b (4 ^ j))
    (upper : ∀ j ≥ J, value b (4 ^ j) ≤ M * 4 ^ j) :
    ∃ w R₀ : ℕ, 0 < w ∧ J + 1 ≤ R₀ ∧
      ∀ k r n : ℕ, k ≤ r → R₀ ≤ r →
        let top := r + n * w
        let H := 4 ^ k
        let A := markPrefix b (4 ^ top)
        let I := Ico (4 ^ (r - k)) (4 ^ (top - k))
        let Z := ∑ i ∈ I,
          (A.filter (fun x => i * H < x ∧ x ≤ (i + 1) * H)).card ^ 2
        n * H ≤ 16672 * m ^ 2 * top * Z :=
  remote_annular_second_moment b code m M J lower upper

end Erdos1191.RemoteAnnularExpectedTypesL8f5

#check Erdos1191.RemoteAnnularPartitionL8f5.binCount
#print axioms Erdos1191.RemoteAnnularPartitionL8f5.binCount
#check Erdos1191.RemoteAnnularPartitionL8f5.energy
#print axioms Erdos1191.RemoteAnnularPartitionL8f5.energy
#check Erdos1191.RemoteAnnularPartitionL8f5.annulus_card_eq_sum
#print axioms Erdos1191.RemoteAnnularPartitionL8f5.annulus_card_eq_sum
#check Erdos1191.RemoteAnnularPartitionL8f5.annulus_sq_le
#print axioms Erdos1191.RemoteAnnularPartitionL8f5.annulus_sq_le
#check Erdos1191.RemoteAnnularPartitionL8f5.energy_consecutive
#print axioms Erdos1191.RemoteAnnularPartitionL8f5.energy_consecutive
#check Erdos1191.RemoteAnnularPartitionL8f5.sum_energy_consecutive
#print axioms Erdos1191.RemoteAnnularPartitionL8f5.sum_energy_consecutive
#check Erdos1191.RemoteAnnularPartitionL8f5.index_windows_disjoint
#print axioms Erdos1191.RemoteAnnularPartitionL8f5.index_windows_disjoint
#check Erdos1191.RemoteAnnularPartitionL8f5.four_pow_boundaries_monotone
#print axioms Erdos1191.RemoteAnnularPartitionL8f5.four_pow_boundaries_monotone
#check Erdos1191.RemoteAnnularPartitionL8f5.sum_energy_four_pow
#print axioms Erdos1191.RemoteAnnularPartitionL8f5.sum_energy_four_pow
#check Erdos1191.RemoteAnnularWindowL8f5.annulus_card
#print axioms Erdos1191.RemoteAnnularWindowL8f5.annulus_card
#check Erdos1191.RemoteAnnularWindowL8f5.window_lower
#print axioms Erdos1191.RemoteAnnularWindowL8f5.window_lower
#check Erdos1191.RemoteAnnularSecondMomentL8f5.remote_annular_second_moment
#print axioms Erdos1191.RemoteAnnularSecondMomentL8f5.remote_annular_second_moment
#print axioms Erdos1191.CodeEnergy.count_lower
#print axioms Erdos1191.UniformCounts.fixed_jumps

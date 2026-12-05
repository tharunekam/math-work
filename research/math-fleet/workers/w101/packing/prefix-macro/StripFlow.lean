import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace OblongPacking

open scoped BigOperators

/-- Summing a potential difference over tile intervals can also be done
one level at a time. Every cut carries exactly `r` copies of its difference. -/
theorem strip_cut_telescope {ι : Type*} (K : Finset ι) (lo hi : ι → ℕ) (H r : ℕ)
    (hbounds : ∀ i ∈ K, lo i < hi i ∧ hi i ≤ H)
    (hcut : ∀ t < H, (K.filter fun i => lo i ≤ t ∧ t < hi i).card = r)
    (w : ℕ → ℤ) :
    (∑ i ∈ K, (w (hi i) - w (lo i))) = (r : ℤ) * (w H - w 0) := by
  let d (t : ℕ) := w (t + 1) - w t
  calc
    _ = ∑ i ∈ K, ∑ t ∈ Finset.range H,
          (if lo i ≤ t ∧ t < hi i then d t else 0) := by
      apply Finset.sum_congr rfl
      intro i hiK
      obtain ⟨hlt, hle⟩ := hbounds i hiK
      rw [← Finset.sum_filter (fun t => lo i ≤ t ∧ t < hi i) d]
      have cut_interval : ((Finset.range H).filter fun t => lo i ≤ t ∧ t < hi i) =
          Finset.Ico (lo i) (hi i) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [cut_interval, Finset.sum_Ico_eq_sub d hlt.le]
      dsimp [d]
      rw [Finset.sum_range_sub, Finset.sum_range_sub]
      omega
    _ = ∑ t ∈ Finset.range H, ∑ i ∈ K,
          (if lo i ≤ t ∧ t < hi i then d t else 0) := Finset.sum_comm
    _ = ∑ t ∈ Finset.range H, (r : ℤ) * d t := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [← Finset.sum_filter (fun i => lo i ≤ t ∧ t < hi i) (fun _ => d t)]
      simp [hcut t (Finset.mem_range.mp ht)]
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub w]

/-- A grading that rises once along every tile immediately counts the tiles. -/
theorem strip_card_of_rank {ι : Type*} (K : Finset ι) (lo hi : ι → ℕ) (H r : ℕ)
    (hbounds : ∀ i ∈ K, lo i < hi i ∧ hi i ≤ H)
    (hcut : ∀ t < H, (K.filter fun i => lo i ≤ t ∧ t < hi i).card = r)
    (rank : ℕ → ℕ) (hzero : rank 0 = 0) (htop : rank H = r)
    (hstep : ∀ i ∈ K, rank (hi i) = rank (lo i) + 1) : K.card = r ^ 2 := by
  have ht := strip_cut_telescope K lo hi H r hbounds hcut (fun v => (rank v : ℤ))
  have unit (i : ι) (hiK : i ∈ K) : (rank (hi i) : ℤ) - rank (lo i) = 1 := by
    rw [hstep i hiK]
    omega
  have h : (K.card : ℤ) = (r : ℤ) ^ 2 := by
    simpa [Finset.sum_congr rfl unit, hzero, htop, pow_two] using ht
  exact_mod_cast h

end OblongPacking

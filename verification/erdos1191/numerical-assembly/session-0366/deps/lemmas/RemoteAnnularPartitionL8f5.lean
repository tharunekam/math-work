import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import lemmas.WeightedFiberCauchyC022

/-!
# Finite partitions of remote annuli

Session `sess-20261211-2248-l8f5`. The bins are the original half-open
physical intervals `(i * H, (i + 1) * H]`. Their population identity, finite
Cauchy bound and adjacent-window energy identities use only finite arithmetic.
The Cauchy step is the previously proved lemma of session c022. No endpoint
code, asymptotic density or registered Erdős 1191 conclusion is assumed here.
-/

open scoped BigOperators

namespace Erdos1191.RemoteAnnularPartitionL8f5

/-- The actual population in one half-open physical bin. -/
noncomputable def binCount (A : Finset ℕ) (H i : ℕ) : ℕ :=
  (A.filter (fun x => i * H < x ∧ x ≤ (i + 1) * H)).card

/-- The sum of squared actual bin populations in a finite index interval. -/
noncomputable def energy (A : Finset ℕ) (H lo hi : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico lo hi, (binCount A H i) ^ 2

private theorem annulus_succ_eq_union (A : Finset ℕ) (H lo hi : ℕ)
    (hlo : lo ≤ hi) :
    A.filter (fun x => lo * H < x ∧ x ≤ (hi + 1) * H) =
      A.filter (fun x => lo * H < x ∧ x ≤ hi * H) ∪
        A.filter (fun x => hi * H < x ∧ x ≤ (hi + 1) * H) := by
  have hleft : lo * H ≤ hi * H := Nat.mul_le_mul_right H hlo
  have hright : hi * H ≤ (hi + 1) * H :=
    Nat.mul_le_mul_right H (Nat.le_succ hi)
  ext x
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hxA, hxlo, hxhi⟩
    by_cases hx : x ≤ hi * H
    · exact Or.inl ⟨hxA, hxlo, hx⟩
    · exact Or.inr ⟨hxA, by omega, hxhi⟩
  · rintro (⟨hxA, hxlo, hxhi⟩ | ⟨hxA, hxlo, hxhi⟩)
    · exact ⟨hxA, hxlo, hxhi.trans hright⟩
    · exact ⟨hxA, by omega, hxhi⟩

private theorem annulus_card_succ (A : Finset ℕ) (H lo hi : ℕ)
    (hlo : lo ≤ hi) :
    (A.filter (fun x => lo * H < x ∧ x ≤ (hi + 1) * H)).card =
      (A.filter (fun x => lo * H < x ∧ x ≤ hi * H)).card + binCount A H hi := by
  have hd : Disjoint
      (A.filter (fun x => lo * H < x ∧ x ≤ hi * H))
      (A.filter (fun x => hi * H < x ∧ x ≤ (hi + 1) * H)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hxhi := (Finset.mem_filter.mp hx).2.2
    have hylo := (Finset.mem_filter.mp hy).2.1
    omega
  calc
    _ = (A.filter (fun x => lo * H < x ∧ x ≤ hi * H) ∪
        A.filter (fun x => hi * H < x ∧ x ≤ (hi + 1) * H)).card :=
      congrArg Finset.card (annulus_succ_eq_union A H lo hi hlo)
    _ = _ := by
      simpa only [binCount] using Finset.card_union_of_disjoint hd

/-- The bins partition exactly the physical annulus. This identity also
covers width zero; positivity is needed only by later applications. -/
theorem annulus_card_eq_sum (A : Finset ℕ) (H lo hi : ℕ) (hlo : lo ≤ hi) :
    (A.filter (fun x => lo * H < x ∧ x ≤ hi * H)).card =
      ∑ i ∈ Finset.Ico lo hi, binCount A H i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlo
  clear hlo
  induction d with
  | zero =>
    simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro x _ hx
    exact (not_lt_of_ge hx.2) hx.1
  | succ d ih =>
    have hstep : lo ≤ lo + d := Nat.le_add_right lo d
    calc
      _ = (A.filter (fun x => lo * H < x ∧ x ≤ (lo + d) * H)).card +
          binCount A H (lo + d) := by
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using
          annulus_card_succ A H lo (lo + d) hstep
      _ = (∑ i ∈ Finset.Ico lo (lo + d), binCount A H i) + binCount A H (lo + d) := by
        rw [ih]
      _ = _ := by
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using
          (Finset.sum_Ico_succ_top hstep (binCount A H)).symm

/-- Finite Cauchy for the actual population of a physical annulus. -/
theorem annulus_sq_le (A : Finset ℕ) (H lo hi : ℕ)
    (hH : 0 < H) (hlo : lo ≤ hi) :
    (A.filter (fun x => lo * H < x ∧ x ≤ hi * H)).card ^ 2 ≤
      (hi - lo) * energy A H lo hi := by
  cases H with
  | zero => omega
  | succ H =>
    rw [annulus_card_eq_sum A (H + 1) lo hi hlo]
    simpa only [energy, Nat.card_Ico] using
      WeightedFiberCauchyC022.sum_sq_le_card_mul_sum_sq
        (Finset.Ico lo hi) (binCount A (H + 1))

/-- Adjacent index intervals concatenate without losing a boundary bin. -/
theorem energy_consecutive (A : Finset ℕ) (H lo mid hi : ℕ)
    (hlo : lo ≤ mid) (hhi : mid ≤ hi) :
    energy A H lo mid + energy A H mid hi = energy A H lo hi := by
  exact Finset.sum_Ico_consecutive (fun i => (binCount A H i) ^ 2) hlo hhi

/-- Any monotone sequence of boundaries gives an exact finite energy sum,
including repeated boundaries and an empty collection of windows. -/
theorem sum_energy_consecutive (A : Finset ℕ) (H : ℕ) (f : ℕ → ℕ)
    (hf : Monotone f) (n : ℕ) :
    (∑ t ∈ Finset.range n, energy A H (f t) (f (t + 1))) =
      energy A H (f 0) (f n) := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact energy_consecutive A H (f 0) (f n) (f (n + 1))
      (hf (Nat.zero_le n)) (hf (Nat.le_succ n))

/-- Nonadjacent or adjacent windows of a monotone boundary sequence share
no index. The right boundary is excluded from each earlier interval. -/
theorem index_windows_disjoint (f : ℕ → ℕ) (hf : Monotone f)
    {s t : ℕ} (hst : s < t) :
    Disjoint (Finset.Ico (f s) (f (s + 1))) (Finset.Ico (f t) (f (t + 1))) := by
  have hst' : s + 1 ≤ t := by omega
  have hbound := hf hst'
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨_, hi'⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hj', _⟩ := Finset.mem_Ico.mp hj
  omega

/-- The four-power boundaries are monotone even when natural subtraction
truncates or the scale spacing is zero. -/
theorem four_pow_boundaries_monotone (r w k : ℕ) :
    Monotone (fun t : ℕ => 4 ^ (r + t * w - k)) := by
  intro s t hst
  exact Nat.pow_le_pow_right (by decide : 0 < 4)
    (Nat.sub_le_sub_right (Nat.add_le_add_left (Nat.mul_le_mul_right w hst) r) k)

/-- Exact energy telescoping for the disjoint four-power scale windows. -/
theorem sum_energy_four_pow (A : Finset ℕ) (H r w k n : ℕ) :
    (∑ t ∈ Finset.range n,
      energy A H (4 ^ (r + t * w - k)) (4 ^ (r + (t + 1) * w - k))) =
      energy A H (4 ^ (r - k)) (4 ^ (r + n * w - k)) := by
  simpa only [Nat.zero_mul, Nat.add_zero] using
    sum_energy_consecutive A H (fun t => 4 ^ (r + t * w - k))
      (four_pow_boundaries_monotone r w k) n

end Erdos1191.RemoteAnnularPartitionL8f5

import Mathlib

/-!
# Exact prefix counts for bounded Legendre queries

The smallest prime factor encodes all prime-divisibility tests below a fixed
cutoff. The rank-tree constructor below counts labels below a threshold.
Each node needs only the number of lower-half labels in an input prefix,
together with verified rank queries for the two stably partitioned children.
-/

namespace W844.RoughRank

def label (cap n : ℕ) : ℕ :=
  if n = 1 then cap + 1 else min (cap + 1) n.minFac

theorem label_iff {cap p : ℕ} (hp : p ≤ cap) (n : ℕ) :
    p < label cap n ↔ ∀ q ∈ Nat.primesLE p, ¬ q ∣ n := by
  have hc : p < cap + 1 := by omega
  by_cases h : n = 1
  · subst n
    constructor
    · intro _ q hq
      exact (Nat.prime_of_mem_primesLE hq).not_dvd_one
    · intro _
      change p < cap + 1
      exact hc
  · rw [label, if_neg h]
    constructor
    · intro small q hq divides
      have high : p < n.minFac := lt_of_lt_of_le small (min_le_right _ _)
      have lower := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primesLE hq).two_le divides
      have upper := Nat.le_of_mem_primesLE hq
      omega
    · intro rough
      apply lt_min hc
      by_contra! low
      exact rough n.minFac (Nat.mem_primesLE.mpr ⟨low, Nat.minFac_prime h⟩) (Nat.minFac_dvd n)

theorem rough_card {cap p : ℕ} (hp : p ≤ cap) (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun k => ∀ q ∈ Nat.primesLE p, ¬ q ∣ k)).card =
      ((Finset.Icc 1 n).filter (fun k => p < label cap k)).card := by
  apply congrArg Finset.card
  ext k
  simp only [Finset.mem_filter, label_iff hp]

def lower (pivot : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter (fun v => decide (v < pivot))

def upper (pivot : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter (fun v => !decide (v < pivot))

def below (threshold : ℕ) (xs : List ℕ) : ℕ :=
  (lower threshold xs).length

theorem take_filtered {α : Type*} (keep : α → Bool) (xs : List α) (n : ℕ) :
    (xs.filter keep).take ((xs.take n).filter keep).length = (xs.take n).filter keep := by
  induction xs generalizing n with
  | nil => simp
  | cons v xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      cases h : keep v <;> simp [h, ih]

theorem split_lengths (pivot : ℕ) (xs : List ℕ) :
    (lower pivot xs).length + (upper pivot xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    by_cases h : v < pivot <;> simp_all [lower, upper] <;> omega

theorem split_count (pivot threshold : ℕ) (xs : List ℕ) :
    below threshold xs =
      if threshold ≤ pivot then below threshold (lower pivot xs)
      else (lower pivot xs).length + below threshold (upper pivot xs) := by
  by_cases ht : threshold ≤ pivot
  · rw [if_pos ht]
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      by_cases hl : v < pivot <;> by_cases hv : v < threshold <;>
        simp_all [below, lower]
      all_goals omega
  · rw [if_neg ht]
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      by_cases hl : v < pivot <;> by_cases hv : v < threshold <;>
        simp_all [below, lower, upper] <;> omega

/-- A rank query counts labels strictly below its threshold in the first n positions. -/
structure Rank (xs : List ℕ) where
  read : ℕ → ℕ → ℕ
  correct : ∀ threshold n, read threshold n = below threshold (xs.take n)

def branch (pivot : ℕ) (xs : List ℕ) (lowCount : ℕ → ℕ)
    (prefix_ok : ∀ n, lowCount n = (lower pivot (xs.take n)).length)
    (left : Rank (lower pivot xs)) (right : Rank (upper pivot xs)) : Rank xs where
  read threshold n :=
    let lo := lowCount n
    if threshold ≤ pivot then left.read threshold lo
    else lo + right.read threshold (min n xs.length - lo)
  correct threshold n := by
    have ll : (lower pivot xs).take (lower pivot (xs.take n)).length = lower pivot (xs.take n) :=
      take_filtered (fun v => decide (v < pivot)) xs n
    have rr : (upper pivot xs).take (upper pivot (xs.take n)).length = upper pivot (xs.take n) :=
      take_filtered (fun v => !decide (v < pivot)) xs n
    have sizes := split_lengths pivot (xs.take n)
    rw [List.length_take] at sizes
    have count : min n xs.length - (lower pivot (xs.take n)).length =
        (upper pivot (xs.take n)).length := by omega
    change (if threshold ≤ pivot then left.read threshold (lowCount n)
      else lowCount n + right.read threshold (min n xs.length - lowCount n)) = _
    rw [prefix_ok n]
    by_cases h : threshold ≤ pivot
    · rw [if_pos h, left.correct, ll]
      simpa only [if_pos h] using (split_count pivot threshold (xs.take n)).symm
    · rw [if_neg h, count, right.correct, rr]
      simpa only [if_neg h] using (split_count pivot threshold (xs.take n)).symm

#print axioms label_iff
#print axioms rough_card
#print axioms branch

end W844.RoughRank

import Mathlib

namespace Erdos25PairPeriod

open Finset

private theorem compatible_of_hit {m n a b x : ℕ}
    (hm : x ≡ a [MOD m]) (hn : x ≡ b [MOD n]) : a ≡ b [MOD m.gcd n] :=
  (hm.symm.of_dvd (Nat.gcd_dvd_left _ _)).trans (hn.of_dvd (Nat.gcd_dvd_right _ _))

/-- Arbitrary residues intersect at precisely one point per least common period
if they agree modulo the gcd; otherwise the intersection is empty. -/
theorem pair_period_card {m n : ℕ} (a b : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    ((range (m.lcm n)).filter fun x => x ≡ a [MOD m] ∧ x ≡ b [MOD n]).card =
      if a ≡ b [MOD m.gcd n] then 1 else 0 := by
  classical
  by_cases agree : a ≡ b [MOD m.gcd n]
  · rw [if_pos agree]
    let c := Nat.chineseRemainder' agree
    have hc : c.val < m.lcm n := Nat.chineseRemainder'_lt_lcm agree hm hn
    have uniq : (range (m.lcm n)).filter (fun x => x ≡ a [MOD m] ∧ x ≡ b [MOD n]) =
        {c.val} := by
      ext x
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hx,h₁,h₂⟩
        have h := Nat.mod_lcm (h₁.trans c.prop.1.symm) (h₂.trans c.prop.2.symm)
        change x % m.lcm n = c.val % m.lcm n at h
        simpa only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hc] using h
      · rintro rfl
        exact ⟨hc,c.prop⟩
    rw [uniq, card_singleton]
  · rw [if_neg agree]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact agree (compatible_of_hit (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2)

/-- Removing an integer number of full periods preserves the two-residue test. -/
private theorem translate_test {L m n a b : ℕ} (dm : m ∣ L) (dn : n ∣ L) (j x : ℕ) :
    (L*j+x ≡ a [MOD m] ∧ L*j+x ≡ b [MOD n]) ↔
      (x ≡ a [MOD m] ∧ x ≡ b [MOD n]) := by
  have one {u : ℕ} (d : u ∣ L) : L*j+x ≡ x [MOD u] := by
    have z := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left d j)).add_right x
    simpa only [Nat.zero_add] using z
  exact ⟨fun h => ⟨(one dm).symm.trans h.1,(one dn).symm.trans h.2⟩,
    fun h => ⟨(one dm).trans h.1,(one dn).trans h.2⟩⟩

theorem pair_count_full_periods {m n : ℕ} (a b : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (t : ℕ) :
    (∑ x ∈ range (m.lcm n * t), if x ≡ a [MOD m] ∧ x ≡ b [MOD n] then 1 else 0) =
      t * (if a ≡ b [MOD m.gcd n] then 1 else 0 : ℕ) := by
  classical
  let L := m.lcm n
  let row := fun x : ℕ => if x ≡ a [MOD m] ∧ x ≡ b [MOD n] then (1:ℕ) else 0
  have base : (∑ x ∈ range L, row x) = if a ≡ b [MOD m.gcd n] then 1 else 0 := by
    simpa [row, L, sum_boole] using pair_period_card a b hm hn
  change (∑ x ∈ range (L*t), row x) = t * _
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.succ_mul]
    congr 1
    calc
      _ = ∑ x ∈ range L, row x := by
        apply sum_congr rfl
        intro x _
        simp only [row, translate_test (Nat.dvd_lcm_left m n) (Nat.dvd_lcm_right m n) t x, L]
      _ = _ := base

#print axioms pair_period_card
#print axioms pair_count_full_periods

end Erdos25PairPeriod

namespace Erdos25PairPeriod
open Finset

/-- Exact cross-term counts on a common ambient period, including incompatible
residues and noncoprime moduli. -/
theorem pair_count_on_period {m n L : ℕ} (a b : ℕ)
    (hm : m ≠ 0) (hn : n ≠ 0) (dm : m ∣ L) (dn : n ∣ L) :
    (∑ x ∈ range L, if x ≡ a [MOD m] ∧ x ≡ b [MOD n] then 1 else 0) =
       if a ≡ b [MOD m.gcd n] then L / m.lcm n else 0 := by
  obtain ⟨t, ht⟩ := Nat.lcm_dvd dm dn
  rw [ht, pair_count_full_periods a b hm hn]
  have hp : 0 < m.lcm n := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hm hn)
  by_cases agree : a ≡ b [MOD m.gcd n] <;> simp [agree, hp]

/-- Sum of squared hit multiplicities is the full ordered-pair CRT formula.
Overlapping, equal and incompatible residues are all included. -/
theorem hit_second_moment {ι : Type*} (I : Finset ι) (q a : ι → ℕ) (L : ℕ)
    (pos : ∀ i ∈ I, q i ≠ 0) (period : ∀ i ∈ I, q i ∣ L) :
    (∑ x ∈ range L, (∑ i ∈ I, if x ≡ a i [MOD q i] then (1:ℕ) else 0)^2) =
      ∑ i ∈ I, ∑ j ∈ I, if a i ≡ a j [MOD (q i).gcd (q j)]
        then L / (q i).lcm (q j) else 0 := by
  classical
  let term := fun x i => if x ≡ a i [MOD q i] then (1:ℕ) else 0
  let joint := fun x i j => if x ≡ a i [MOD q i] ∧ x ≡ a j [MOD q j] then (1:ℕ) else 0
  change (∑ x ∈ range L, (∑ i ∈ I, term x i)^2) = _
  calc
    _ = ∑ x ∈ range L, ∑ i ∈ I, ∑ j ∈ I, joint x i j := by
      apply sum_congr rfl
      intro x _
      rw [pow_two, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases hi : x ≡ a i [MOD q i] <;> by_cases hj : x ≡ a j [MOD q j] <;>
        simp [term, joint, hi, hj]
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ range L, joint x i j := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      exact pair_count_on_period (a i) (a j) (pos i hi) (pos j hj) (period i hi) (period j hj)

#print axioms pair_count_on_period
#print axioms hit_second_moment
end Erdos25PairPeriod

namespace Erdos25PairPeriod
open Finset

/-- Weighted CRT form of the second moment, for arbitrary real coefficients.
The integer period is never constructed, enumerated or assumed squarefree. -/
theorem weighted_hit_second_moment {ι : Type*} (I : Finset ι) (q a : ι → ℕ)
    (w : ι → ℝ) (L : ℕ) (pos : ∀ i ∈ I, q i ≠ 0) (period : ∀ i ∈ I, q i ∣ L) :
    (∑ x ∈ range L, (∑ i ∈ I, if x ≡ a i [MOD q i] then w i else 0)^2) =
      ∑ i ∈ I, ∑ j ∈ I, (w i*w j) *
        (if a i ≡ a j [MOD (q i).gcd (q j)] then ((L/(q i).lcm (q j) : ℕ):ℝ) else 0) := by
  classical
  let term := fun x i => if x ≡ a i [MOD q i] then w i else 0
  let joint := fun x i j => if x ≡ a i [MOD q i] ∧ x ≡ a j [MOD q j] then (1:ℝ) else 0
  have count (i j : ι) (hi : i ∈ I) (hj : j ∈ I) :
      (∑ x ∈ range L, joint x i j) =
        if a i ≡ a j [MOD (q i).gcd (q j)] then ((L/(q i).lcm (q j) : ℕ):ℝ) else 0 := by
    dsimp only [joint]
    exact_mod_cast (pair_count_on_period (a i) (a j) (pos i hi) (pos j hj) (period i hi) (period j hj))
  change (∑ x ∈ range L, (∑ i ∈ I, term x i)^2) = _
  calc
    _ = ∑ x ∈ range L, ∑ i ∈ I, ∑ j ∈ I, (w i*w j)*joint x i j := by
      apply sum_congr rfl
      intro x _
      rw [pow_two, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases hi : x ≡ a i [MOD q i] <;> by_cases hj : x ≡ a j [MOD q j] <;>
        simp [term, joint, hi, hj]
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ range L, (w i*w j)*joint x i j := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      rw [← mul_sum, count i j hi hj]

#print axioms weighted_hit_second_moment
end Erdos25PairPeriod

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

import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

theorem odd_power_positive_factor (b j t : ℕ) (hb : 2 ≤ b) (hj : Odd j) :
    b+1 ∣ b^j+1 ∧ b+1 ∣ b^(2^(t+1))-1 := by
  have hcast : (b : ZMod (b+1)) + 1 = 0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using (ZMod.natCast_self (b+1))
  have hneg : (b : ZMod (b+1)) = -1 := eq_neg_of_add_eq_zero_left hcast
  constructor
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hneg,hj.neg_one_pow,neg_add_cancel]
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hp : 1 ≤ b^(2^(t+1)) := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub hp,Nat.cast_pow,Nat.cast_one,hneg]
    have he : 2^(t+1)=2*(2^t) := by rw [pow_succ,Nat.mul_comm]
    rw [he,pow_mul]
    norm_num

theorem root_divisor_for_power_of_two_dimension (s j b : ℕ) (hb : 2 ≤ b)
    (hj : 0 < j) (hjs : j < 2^s) :
    ∃ g : ℕ, 1 < g ∧ g ∣ b^j+1 ∧ g ∣ b^(2^s)-1 := by
  induction s generalizing j b with
  | zero => simp at hjs; omega
  | succ s ih =>
    rcases Nat.even_or_odd j with he | ho
    · obtain ⟨k,hk⟩ := he
      have hs : 2^(s+1)=2*(2^s) := by rw [pow_succ,Nat.mul_comm]
      have hjk : j=2*k := by omega
      rw [hs] at hjs
      obtain ⟨g,hg,hg1,hg2⟩ := ih k (b^2) (by nlinarith) (by omega) (by omega)
      refine ⟨g,hg,?_,?_⟩
      · simpa only [hjk,pow_mul] using hg1
      · simpa only [hs,pow_mul] using hg2
    · obtain ⟨h1,h2⟩ := odd_power_positive_factor b j s hb ho
      exact ⟨b+1, by omega,h1,h2⟩

theorem gcd_gap_away_from_middle {m j : ℕ} (hm : 10 ≤ m)
    (hj : 0 < j) (hjm : j < m) (hh : j+j ≠ m) : m.gcd (j+j)+4 < m := by
  let g := m.gcd (j+j)
  have hgm : g ∣ m := Nat.gcd_dvd_left _ _
  have hgj : g ∣ j+j := Nat.gcd_dvd_right _ _
  have hproper : g ≠ m := by
    intro h
    rw [h] at hgj
    obtain ⟨k,hk⟩ := hgj
    have h1 : k ≠ 0 := by rintro rfl; simp at hk; omega
    have h2 : k < 2 := by
      by_contra! h
      have ht := Nat.mul_le_mul_left m h
      omega
    have hk1 : k=1 := by omega
    rw [hk1,Nat.mul_one] at hk
    exact hh hk
  obtain ⟨r,hr⟩ := hgm
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; omega
  have hr1 : r ≠ 1 := by rintro rfl; rw [Nat.mul_one] at hr; exact hproper hr.symm
  have hr2 : 2 ≤ r := by omega
  have hbound := Nat.mul_le_mul_left g hr2
  change g+4 < m
  omega

theorem exists_nontrivial_unity_of_common_divisor {m k g : ℕ} (hm : 0 < m) (hg : 1 < g)
    (hk : g ∣ k) (hgm : g ∣ 2^m-1) :
    ∃ z : GaloisField 2 m, z ≠ 1 ∧ z^k=1 := by
  let K := GaloisField 2 m
  obtain ⟨v,hv⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Kˣ)).mp inferInstance
  have hv' : orderOf v = 2^m-1 := by rw [hv,Nat.card_units,GaloisField.card 2 m hm.ne']
  let u := v^(orderOf v / g)
  have hu : orderOf u = g := by
    apply orderOf_pow_orderOf_div
    · rw [hv]
      exact Nat.card_pos.ne'
    · rwa [hv']
  refine ⟨(u : K),?_,?_⟩
  · intro h
    have h1 : u=1 := Units.ext h
    rw [h1,orderOf_one] at hu
    omega
  · obtain ⟨r,hr⟩ := hk
    have ho := pow_orderOf_eq_one u
    rw [hu] at ho
    have hp : u^k=1 := by rw [hr,pow_mul,ho,one_pow]
    exact congrArg Units.val hp

end MathFleet.W23.A401119

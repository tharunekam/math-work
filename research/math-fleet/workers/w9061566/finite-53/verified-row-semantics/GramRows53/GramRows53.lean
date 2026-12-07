import OffsetValues53
import ConcreteTables53
import VectorGramCut

open Finset AdditiveCombinatorics

namespace Erdos28.Sparse53.Cert53

set_option maxRecDepth 10000

open SpectralTable.Certificate53

theorem spectrum_row (T : Finset ℕ) (h : Hyp T) (i : ℕ) (y : ℤ)
    (matched : y=center (tableKey i)) : UpperRow tables (.spectrum i y) T := by
  subst y
  have cut := spectral_rows (tableKey i) T h.contained
  rw [h.card] at cut
  simp only [Nat.cast_ofNat, show (53:ℤ)^2 = 2809 by norm_num, mul_assoc, sub_eq_add_neg] at cut
  simp only [UpperRow,decode,Form.value_append,sumForm_value T h,differences_value,
    members_value T h,tables,neg_mul,Finset.sum_neg_distrib,mul_assoc,← Finset.mul_sum,
    sub_eq_add_neg]
  nlinarith only [cut]

private theorem dot_five (a b : ℕ) :
    (∑ i ∈ Finset.range 5, fiveFeature i a * fiveFeature i b) =
      FivePacking.centeredDot (FiveRows.feature a) (FiveRows.feature b) := by
  simp [Finset.sum_range_succ,fiveFeature,FivePacking.centeredDot,FivePacking.C]

private theorem pair_five (a b : ℕ) (ha : a≤328) (hb : b≤328) :
    (∑ i ∈ Finset.range 5, fiveFeature i a * fiveFeature i b) ≤
      FiveRows.weight ((a:ℤ)-(b:ℤ)).natAbs - 10474637 - FiveRows.phase (a+b) + 5926 := by
  by_cases ord : b≤a
  · have e : (a:ℤ)-(b:ℤ) = ((a-b:ℕ):ℤ) := (Int.ofNat_sub ord).symm
    rw [dot_five,e]
    exact FiveRows.pair_bound a b (by omega) ord
  · have rev : a≤b := by omega
    have e : (a:ℤ)-(b:ℤ) = -((b-a:ℕ):ℤ) := by rw [Int.ofNat_sub rev]; ring
    have swap : (∑ i ∈ Finset.range 5, fiveFeature i a * fiveFeature i b) =
        ∑ i ∈ Finset.range 5, fiveFeature i b * fiveFeature i a :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [swap,dot_five,e,Int.natAbs_neg,Nat.add_comm a b]
    exact FiveRows.pair_bound b a (by omega) rev

private theorem center_sum (T : Finset ℕ) (c : List ℤ) :
    (∑ a ∈ T, 2*centerDot tables c a) =
      2*(∑ i ∈ Finset.range 5, getElem! c i * (∑ a ∈ T, fiveFeature i a)) := by
  rw [← Finset.mul_sum]
  congr 1
  simp only [centerDot,tables,range_list_sum,Finset.mul_sum]
  exact Finset.sum_comm

theorem five_row (T : Finset ℕ) (h : Hyp T) (c : List ℤ) : UpperRow tables (.five c) T := by
  have cut := FinsetCollision.vector_gram_cut (Finset.range 5) T 328 h.contained
    fiveFeature FiveRows.weight FiveRows.phase (fun i => getElem! c i) 10474637 5926
    (fun a ha b hb => pair_five a b (h.contained a ha) (h.contained b hb))
  rw [h.card] at cut
  simp only [Nat.cast_ofNat, show (53:ℤ)^2 = 2809 by norm_num, mul_assoc, sub_eq_add_neg] at cut
  simp only [UpperRow,decode,Form.value_append,sumForm_value T h,differences_value,
    members_value T h]
  rw [center_sum T c]
  simp only [tables,range_list_sum,neg_mul,Finset.sum_neg_distrib,mul_assoc,
    ← Finset.mul_sum,sub_eq_add_neg]
  norm_num only [Nat.cast_ofNat, show (2:ℕ)*328=656 by decide] at cut ⊢
  convert cut using 1 <;> ring

end Erdos28.Sparse53.Cert53

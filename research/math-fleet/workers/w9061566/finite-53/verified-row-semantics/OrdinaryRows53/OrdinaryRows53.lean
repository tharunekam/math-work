import BlockValues53
import SpectralMoments

open Finset AdditiveCombinatorics

namespace Erdos28.Sparse53

set_option maxRecDepth 10000

def EqRow (t : Tables) (tag : Tag) (T : Finset ℕ) : Prop :=
  Form.value (actual T) (decode t tag).terms = (decode t tag).rhs

def UpperRow (t : Tables) (tag : Tag) (T : Finset ℕ) : Prop :=
  Form.value (actual T) (decode t tag).terms ≤ (decode t tag).rhs

theorem card_row (t : Tables) (T : Finset ℕ) (h : Hyp T) : EqRow t .card T := by
  simp [EqRow,decode,members_value T h,h.card]

theorem one_row (t : Tables) (s : ℕ) (hs : s≤656) (T : Finset ℕ) (h : Hyp T) :
    EqRow t (.one s) T := by
  simp only [EqRow,decode,site_value T h s hs]

theorem parity_row (t : Tables) (s : ℕ) (hs : s≤656) (even : s%2=0)
    (T : Finset ℕ) (h : Hyp T) : EqRow t (.parity s) T := by
  have atHalf := SiteRows.even_site_parity T (s/2)
  have e : 2*(s/2)=s := by omega
  rw [e] at atHalf
  simp only [EqRow,decode,Form.value_append,site_value T h s hs,Form.value,add_zero,
    read_member T _ (show s/2≤328 by omega),neg_one_mul,atHalf,add_neg_cancel]

theorem mass_row (t : Tables) (T : Finset ℕ) (h : Hyp T) : EqRow t .mass T := by
  simp only [EqRow,decode,sumForm_value T h,one_mul]
  have hm := FinsetCollision.sumRep_mass T 328 h.contained
  rw [h.card] at hm
  exact_mod_cast hm

theorem dmass_row (t : Tables) (T : Finset ℕ) (h : Hyp T) : EqRow t .dmass T := by
  simp only [EqRow,decode,differences_value,one_mul]
  rw [DifferenceRows.positive_mass T 328 h.contained,h.card]
  norm_num

theorem odd_row (t : Tables) (T : Finset ℕ) (h : Hyp T) : EqRow t .odd T := by
  simp only [EqRow,decode,Form.value_append,sumForm_value T h,differences_value,mul_assoc,
    ← Finset.mul_sum]
  have hm := FinsetCollision.odd_moment T 328 h.contained
  linarith

theorem m1_row (t : Tables) (T : Finset ℕ) (h : Hyp T) : EqRow t .m1 T := by
  simp only [EqRow,decode,Form.value_append,sumForm_value T h,members_value T h,← Finset.mul_sum]
  have hm := FinsetCollision.first_moment T 328 h.contained
  rw [h.card] at hm
  simp only [Nat.cast_ofNat] at hm
  linarith only [hm]

theorem m2_row (t : Tables) (T : Finset ℕ) (h : Hyp T) : EqRow t .m2 T := by
  simp only [EqRow,decode,Form.value_append,sumForm_value T h,differences_value,
    members_value T h,mul_assoc,← Finset.mul_sum]
  have hm := FinsetCollision.second_moment T 328 h.contained
  rw [h.card] at hm
  simp only [Nat.cast_ofNat] at hm
  linarith only [hm]

theorem quad_row (t : Tables) (p j : ℕ) (hp : p≤328) (T : Finset ℕ) :
    UpperRow t (.quad p j) T := by
  simpa only [UpperRow,decode,Form.value,add_zero,read_diff T p hp,read_square T p hp,
    neg_one_mul,sub_eq_add_neg] using DifferenceRows.difference_tangent T p (j : ℤ)

end Erdos28.Sparse53

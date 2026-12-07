import Decode53
import SiteRows
import DifferenceRows

open Finset AdditiveCombinatorics

namespace Erdos28.Sparse53

structure Hyp (T : Finset ℕ) : Prop where
  contained : ∀ a ∈ T, a ≤ 328
  zero_mem : 0 ∈ T
  one_mem : 1 ∈ T
  card : T.card = 53
  cover : ∀ s ≤ 328, 0 < sumRep (T : Set ℕ) s
  cap : ∀ s ≤ 656, sumRep (T : Set ℕ) s ≤ 7

noncomputable def actual (T : Finset ℕ) (i : ℕ) : ℤ :=
  if i<329 then PairMask.bit T i else
  if i<5585 then SiteRows.z T ((i-329)/8) ((i-329)%8) else
  if i<5914 then (FinsetCollision.differenceRep T ((i-5585 : ℕ) : ℤ) : ℤ) else
  if i<6243 then (FinsetCollision.differenceRep T ((i-5914 : ℕ) : ℤ) : ℤ)^2 else 0

theorem read_member (T : Finset ℕ) (a : ℕ) (ha : a≤328) :
    actual T (.member a : Coord).code = PairMask.bit T a := by
  simp only [Coord.code,min_eq_left ha,actual,if_pos (show a<329 by omega)]

theorem read_site (T : Finset ℕ) (s j : ℕ) (hs : s≤656) (hj : j≤7) :
    actual T (.site s j : Coord).code = SiteRows.z T s j := by
  have h1 : ¬329+8*s+j<329 := by omega
  have h2 : 329+8*s+j<5585 := by omega
  have h3 : (329+8*s+j-329)/8=s := by omega
  have h4 : (329+8*s+j-329)%8=j := by omega
  simp only [Coord.code,min_eq_left hs,min_eq_left hj,actual,if_neg h1,if_pos h2,h3,h4]

theorem read_diff (T : Finset ℕ) (h : ℕ) (hh : h≤328) :
    actual T (.diff h : Coord).code = (FinsetCollision.differenceRep T (h : ℤ) : ℤ) := by
  simp only [Coord.code,min_eq_left hh,actual,if_neg (show ¬5585+h<329 by omega),
    if_neg (show ¬5585+h<5585 by omega),if_pos (show 5585+h<5914 by omega),Nat.add_sub_cancel_left]

theorem read_square (T : Finset ℕ) (h : ℕ) (hh : h≤328) :
    actual T (.square h : Coord).code = (FinsetCollision.differenceRep T (h : ℤ) : ℤ)^2 := by
  simp only [Coord.code,min_eq_left hh,actual,if_neg (show ¬5914+h<329 by omega),
    if_neg (show ¬5914+h<5585 by omega),if_neg (show ¬5914+h<5914 by omega),
    if_pos (show 5914+h<6243 by omega),Nat.add_sub_cancel_left]

theorem actual_boxes (T : Finset ℕ) (h : Hyp T) (i : ℕ) :
    lo i ≤ actual T i ∧ actual T i ≤ hi i := by
  by_cases m : i<329
  · have ub : i<5585 := by omega
    simp only [actual,hi,lo,if_pos m,if_pos ub]
    by_cases small : i<2
    · have e : i=0 ∨ i=1 := by omega
      rcases e with rfl|rfl <;> simp [PairMask.bit,h.zero_mem,h.one_mem]
    · by_cases inside : i∈T <;> simp [small,PairMask.bit,inside]
  · have l : ¬i<2 := by omega
    by_cases site : i<5585
    · simp only [lo,hi,actual,if_neg m,if_neg l,if_pos site]
      exact SiteRows.z_box _ _ _
    · by_cases diff : i<5914
      · simp only [lo,hi,actual,if_neg m,if_neg l,if_neg site,if_pos diff]
        refine ⟨by positivity,?_⟩
        have bound := DifferenceRows.count_bound T 328 (i-5585) h.contained
        rw [h.card] at bound
        exact_mod_cast bound
      · by_cases square : i<6243
        · simp only [lo,hi,actual,if_neg m,if_neg l,if_neg site,if_neg diff,if_pos square]
          refine ⟨sq_nonneg _,?_⟩
          have bound := DifferenceRows.square_bound T 328 (i-5914) h.contained
          rw [h.card] at bound
          exact_mod_cast bound
        · simp [lo,hi,actual,m,l,site,diff,square]

end Erdos28.Sparse53

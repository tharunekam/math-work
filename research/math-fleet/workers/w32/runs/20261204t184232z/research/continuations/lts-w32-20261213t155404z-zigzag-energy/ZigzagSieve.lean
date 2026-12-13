
namespace Fleet661.ZigzagSieve

def bitValue (e : Bool) : ℤ := if e then 1 else 0

def zigWord (q : ℕ) (w : Fin q × Bool) : ℤ × ℤ :=
  ((w.1.val : ℤ) + bitValue w.2, w.1.val)

def zigDiff (q : ℕ) (e : (Fin q × Bool) × (Fin q × Bool)) : ℤ × ℤ :=
  ((zigWord q e.1).1 - (zigWord q e.2).1,
   (zigWord q e.1).2 - (zigWord q e.2).2)

def zigFiber (q : ℕ) (d : ℤ × ℤ) :
    Finset ((Fin q × Bool) × (Fin q × Bool)) :=
  Finset.univ.filter (fun e => zigDiff q e = d)

theorem odd_bit_pair_unique (a b c d : Bool)
    (h : bitValue a - bitValue b = bitValue c - bitValue d)
    (hn : bitValue a - bitValue b ≠ 0) : a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [bitValue] at *

/-- At most q ordered representations of any local odd difference. -/
theorem odd_fiber_card (q : ℕ) (d : ℤ × ℤ) (hodd : d.1 ≠ d.2) :
    (zigFiber q d).card ≤ q := by
  classical
  calc
    _ ≤ (Finset.univ : Finset (Fin q)).card := by
      apply Finset.card_le_card_of_injOn
        (fun e : (Fin q × Bool) × (Fin q × Bool) => e.1.1)
      · intro e _
        exact Finset.mem_univ _
      · intro x hx y hy hxy
        have hx' : zigDiff q x = d := (Finset.mem_filter.mp hx).2
        have hy' : zigDiff q y = d := (Finset.mem_filter.mp hy).2
        have h2x := congrArg Prod.snd hx'
        have h2y := congrArg Prod.snd hy'
        change (x.1.1.val : ℤ) - x.2.1.val = d.2 at h2x
        change (y.1.1.val : ℤ) - y.2.1.val = d.2 at h2y
        change x.1.1 = y.1.1 at hxy
        have hidx : x.2.1 = y.2.1 := by
          apply Fin.ext
          rw [hxy] at h2x
          omega
        have h1x := congrArg Prod.fst hx'
        have h1y := congrArg Prod.fst hy'
        change (x.1.1.val : ℤ) + bitValue x.1.2 -
          ((x.2.1.val : ℤ) + bitValue x.2.2) = d.1 at h1x
        change (y.1.1.val : ℤ) + bitValue y.1.2 -
          ((y.2.1.val : ℤ) + bitValue y.2.2) = d.1 at h1y
        have hbx : bitValue x.1.2 - bitValue x.2.2 = d.1 - d.2 := by
          linarith only [h1x,h2x]
        have hby : bitValue y.1.2 - bitValue y.2.2 = d.1 - d.2 := by
          linarith only [h1y,h2y]
        have hn : bitValue x.1.2 - bitValue x.2.2 ≠ 0 := by
          rw [hbx]
          exact sub_ne_zero.mpr hodd
        have hb := odd_bit_pair_unique x.1.2 x.2.2 y.1.2 y.2.2
          (hbx.trans hby.symm) hn
        exact Prod.ext (Prod.ext hxy hb.1) (Prod.ext hidx hb.2)
    _ = q := by simp

def localDiffs (q : ℕ) (flip : Bool) : Finset (ℤ × ℤ) :=
  ((Finset.univ : Finset ((Fin q × Bool) × (Fin q × Bool))).filter
    (fun e => (e.1.2 != e.2.2) = flip)).image (zigDiff q)

theorem local_counts_three :
    (localDiffs 3 false).card = 5 ∧ (localDiffs 3 true).card = 10 ∧
    ((localDiffs 3 false) ∩ (localDiffs 3 true)).card = 0 := by decide

theorem local_counts_four :
    (localDiffs 4 false).card = 7 ∧ (localDiffs 4 true).card = 14 ∧
    ((localDiffs 4 false) ∩ (localDiffs 4 true)).card = 0 := by decide

theorem local_counts_five :
    (localDiffs 5 false).card = 9 ∧ (localDiffs 5 true).card = 18 ∧
    ((localDiffs 5 false) ∩ (localDiffs 5 true)).card = 0 := by decide

theorem parity_vectors_twice (q : ℤ) (b : ℕ) :
    2*(Fleet661.MixedBisectors.parityCount (2*q-1) (4*q-2) b).2 =
      (6*q-3)^b-(-(2*q-1))^b := by
  have hs : (2*q-1)+(4*q-2)=6*q-3 := by ring
  have hd : (2*q-1)-(4*q-2)=-(2*q-1) := by ring
  rw [Fleet661.MixedBisectors.parityCount_odd_twice,hs,hd]

/-- Exact scalar merger from the phase sweep, not a formal Gram equality. -/
theorem pinned_exception_95 :
    ((161 : ℤ)-(-98))^2+((-105 : ℤ)-(-191))^2 = 74477 ∧
    ((161 : ℤ)-100)^2+((-105 : ℤ)-161)^2 = 74477 ∧
    (1:ℤ)^2+0^2+(-2)^2+(-2)^2 ≠ 1^2+1^2+0^2+1^2 := by norm_num

theorem pinned_exception_78 :
    (1014:ℤ)^2+(-1349)^2 = 2847997 ∧
    (1566:ℤ)^2+629^2 = 2847997 ∧
    (1:ℤ)*1 ≠ 3*2 := by norm_num

theorem witness_weights_95 :
    (163:ℤ)^2+74^2 = 32045 ∧ (-178:ℤ)^2+19^2 = 32045 ∧
    (-2:ℤ)^2+(-179)^2 = 32045 ∧ (-46:ℤ)^2+173^2 = 32045 := by norm_num

/-- The norm of a cleared signed relation in two real coordinates. -/
theorem relation_norm_bound (x y r : ℝ)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : 0 ≤ r) :
    x^2+y^2 ≤ 2*r^2 := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have h1 := mul_nonneg (sub_nonneg.mpr hx'.2) (by linarith only [hx'.1] : 0 ≤ r+x)
  have h2 := mul_nonneg (sub_nonneg.mpr hy'.2) (by linarith only [hy'.1] : 0 ≤ r+y)
  nlinarith only [h1,h2]

end Fleet661.ZigzagSieve

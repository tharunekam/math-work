import RealizedMatrix

namespace Erdos142Interval90.CrossingMatrix
open FourTermInterval FourTermInterval.Extrema FourTermInterval.AvailabilityCatalogue

/-- The first branch inherits the already refined exclusion mask. After
selecting a site the surviving right-hand words can force further points. -/
def search (score : Nat → Nat → Nat → Nat) (e : Encoding) (rows : Nat → List (Cut e)) :
    Nat → Nat → Nat → Nat → Nat → Bool → Bool
  | _, _, _, 0, c, _ => decide (c ≠ 0)
  | 0, _, _, _+1, _, _ => false
  | n+1, p, b, k+1, c, fresh =>
    if c = 0 then false else
      let bound := if fresh then strengthen e p b c else b
      decide (k+1 ≤ score 0 (n+1) bound) &&
        (search score e rows n p bound (k+1) c false ||
        (!bound.testBit n &&
         let active := p ||| 2^n
         search score e rows n active bound k (cuts active c (rows n)) true))

theorem join_search {score : Nat → Nat → Nat → Nat} {e : Encoding} {rows : Nat → List (Cut e)}
    {n p b k c v : Nat} {fresh : Bool} (maskEq : (if fresh then strengthen e p b c else b) = v)
    (left : search score e rows n p v (k+1) c false = false)
    (right : search score e rows n (p ||| 2^n) v k (cuts (p ||| 2^n) c (rows n)) true = false) :
    search score e rows (n+1) p b (k+1) c fresh = false := by
  by_cases empty : c = 0
  · simp only [search,if_pos empty]
  · simp only [search,if_neg empty,maskEq,left,right,Bool.and_false,Bool.or_self]

theorem join_omitted {score : Nat → Nat → Nat → Nat} {e : Encoding} {rows : Nat → List (Cut e)}
    {n p b k c v : Nat} {fresh : Bool} (maskEq : (if fresh then strengthen e p b c else b) = v)
    (blocked : v.testBit n = true) (left : search score e rows n p v (k+1) c false = false) :
    search score e rows (n+1) p b (k+1) c fresh = false := by
  by_cases empty : c = 0
  · simp only [search,if_pos empty]
  · simp [search,empty,maskEq,left,blocked]

theorem search_complete (score : Nat → Nat → Nat → Nat) (validated : ValidScore 45 score)
    (e : Encoding) (rows : Nat → List (Cut e)) (n p b k c : Nat) (fresh : Bool)
    (inside : n ≤ 45) (actual : Realized e n p b k c) : search score e rows n p b k c fresh = true := by
  obtain ⟨s,i,free,cols,on,off,enough,live⟩ := actual
  have front : Free s 45 := fun a d hp hi => free a d hp (by omega)
  induction n generalizing p b k c fresh with
  | zero =>
    have eq : k = 0 := Nat.eq_zero_of_le_zero (by simpa only [count] using enough)
    subst k
    apply decide_eq_true
    intro vanish
    simp [vanish] at live
  | succ n ih =>
    have nonempty : c ≠ 0 := by
      intro vanish
      simp [vanish] at live
    cases k with
    | zero => exact decide_eq_true nonempty
    | succ k =>
      let bound := if fresh then strengthen e p b c else b
      have clear (j : Nat) (hit : bound.testBit j = true) : s j = false := by
        cases choose : fresh with
        | false => exact off j (by simpa [bound,choose] using hit)
        | true => exact strengthen_sound free live cols on off j (by simpa [bound,choose] using hit)
      have room := Nat.le_trans enough (validated s front 0 (n+1) bound (by omega) clear)
      simp only [search,if_neg nonempty]
      change (decide (k+1 ≤ score 0 (n+1) bound) && _) = true
      rw [decide_eq_true room,Bool.true_and,Bool.or_eq_true]
      have split : count s 0 (n+1) = count s 0 n + (if s n then 1 else 0) := by
        simpa [count] using count_append s 0 n 1
      cases chosen : s n with
      | false =>
        left
        apply ih p bound (k+1) c false (by omega) on clear _ live
        simp [chosen] at split
        omega
      | true =>
        right
        have allowed : bound.testBit n = false := by
          apply Bool.eq_false_iff.mpr
          intro hit
          exact Bool.noConfusion (chosen.symm.trans (clear n hit))
        rw [Bool.and_eq_true]
        refine ⟨congrArg Bool.not allowed, ?_⟩
        have next (j : Nat) (bit : (p ||| 2^n).testBit j = true) : s j = true := by
          rw [Nat.testBit_or,Bool.or_eq_true] at bit
          rcases bit with old | new
          · exact on j old
          · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at new
            simpa only [show j=n by omega] using chosen
        apply ih _ bound k _ true (by omega) next clear _ (cuts_preserve free cols (fun j _ y => next j y) (rows n) c live)
        simp [chosen] at split
        omega

theorem search_upper {s : Nat → Bool} (free : Free s 90) (score : Nat → Nat → Nat → Nat)
    (valid : ValidScore 45 score) (e : Encoding) (rows : Nat → List (Cut e))
    (represented : Represents e.domain e.column s) (k : Nat)
    (closed : search score e rows 45 0 0 k e.domain true = false) : count s 0 45 < k := by
  apply false_of_negative_root _ free represented
  intro actual
  exact Bool.noConfusion (closed.symm.trans (search_complete score valid e rows 45 0 0 k e.domain true (by decide) actual))

theorem from_contained {s : Nat → Bool} (free : Free s 90) (e : Encoding) (target : Nat)
    (universal : ∀ {t : Nat → Bool}, Free t 90 → Represents e.domain e.column t → count t 0 45 < target)
    (i : Nat) (live : e.domain.testBit i = true)
    (sub : ∀ j < 45, (e.column j).testBit i = true → s (45+j) = true) : count s 0 45 < target := by
  let t : Nat → Bool := fun j => if j < 45 then s j else decide (j < 90) && (e.column (j-45)).testBit i
  have included (j : Nat) (on : t j = true) : s j = true := by
    by_cases early : j < 45
    · simpa only [t,if_pos early] using on
    · have both : j < 90 ∧ (e.column (j-45)).testBit i = true := by
        simpa only [t,if_neg early,Bool.and_eq_true,decide_eq_true_eq] using on
      have selected := sub (j-45) (by omega) both.2
      simpa only [show 45+(j-45)=j by omega] using selected
  have legal : Free t 90 := by
    intro a d pos room p0 p1 p2 p3
    exact free a d pos room (included _ p0) (included _ p1) (included _ p2) (included _ p3)
  have represents : Represents e.domain e.column t := by
    refine ⟨i,live,?_⟩
    intro j hj
    simp [t,show ¬ 45+j < 45 by omega,show 45+j < 90 by omega]
  have result := universal legal represents
  have same : count t 0 45 = count s 0 45 := by
    apply GroupedMask.count_agree
    intro j _ hj
    simp only [t,if_pos (show j < 45 by omega)]
  simpa only [same] using result

theorem from_prefix {s : Nat → Bool} (free : Free s 90) (e : Encoding) (target : Nat)
    (universal : ∀ {t : Nat → Bool}, Free t 90 → Represents e.domain e.column t → count t 0 45 < target)
    (covered : e.Covers (mask s 45 23)) : count s 0 45 < target := by
  obtain ⟨index,_,live,cols⟩ := covered
  apply from_contained free e target universal index live
  intro j hj hit
  have selected := (cols j hj).symm.trans hit
  by_cases early : j < 23
  · rw [mask_testBit s 45 23 j early] at selected
    exact selected
  · have bound := Erdos142Interval90.TruthColumns.mask_bounded s 45 23
    have high := Nat.ge_two_pow_of_testBit selected
    have pow := Nat.pow_le_pow_right Nat.zero_lt_two (show 23 ≤ j by omega)
    omega

end Erdos142Interval90.CrossingMatrix

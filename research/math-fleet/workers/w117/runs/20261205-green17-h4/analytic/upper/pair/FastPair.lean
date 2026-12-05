import UpperBase

/-! Bitsets for red points to the left and for endpoints forbidden to the right. -/

namespace Green17Upper.Fast

def go : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, k => decide (k = 0)
  | n+1, left, blocked, k =>
    if k = 0 then true else if n+1 < k then false else
      go n (left <<< 1) (blocked >>> 1) k ||
        (!blocked.testBit 0 && go n ((left <<< 1) ||| 2) ((blocked ||| left) >>> 1) (k-1))

private def Behind (f : Nat → Bool) (i left : Nat) : Prop :=
  ∀ j, left.testBit j = true → 0 < j ∧ j ≤ i ∧ f (i-j) = true

private def Blocked (f : Nat → Bool) (w i blocked : Nat) : Prop :=
  ∀ j, i+j < w → blocked.testBit j = true → f (i+j) = false

private theorem behind_shift {f i left} (old : Behind f i left) :
    Behind f (i+1) (left <<< 1) := by
  intro j h
  rw [Nat.testBit_shiftLeft] at h
  cases j with
  | zero => simp at h
  | succ j =>
    simp only [Nat.le_add_left, decide_true, Bool.true_and, Nat.add_sub_cancel] at h
    have ⟨hp, hl, red⟩ := old j h
    exact ⟨by omega,by omega,by rwa [show i+1-(j+1)=i-j by omega]⟩

private theorem behind_select {f i left} (old : Behind f i left) (red : f i = true) :
    Behind f (i+1) ((left <<< 1) ||| 2) := by
  intro j h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with before | now
  · exact behind_shift old _ before
  · change (2^1 : Nat).testBit j = true at now
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at now
    subst j
    exact ⟨by decide,by omega,by simpa using red⟩

private theorem blocked_shift {f w i blocked} (old : Blocked f w i blocked) :
    Blocked f w (i+1) (blocked >>> 1) := by
  intro j limit h
  rw [Nat.testBit_shiftRight] at h
  rw [Nat.add_assoc] at limit ⊢
  exact old _ limit h

private theorem blocked_select {f w i left blocked} (free : NoAP f w)
    (old : Blocked f w i blocked) (behind : Behind f i left) (red : f i = true) :
    Blocked f w (i+1) ((blocked ||| left) >>> 1) := by
  intro j limit h
  rw [Nat.testBit_shiftRight,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with ban | previous
  · rw [Nat.add_assoc] at limit ⊢
    exact old _ limit ban
  · have ⟨dp,le,first⟩ := behind (1+j) previous
    cases last : f (i+1+j) with
    | false => rfl
    | true =>
      apply False.elim
      apply free (i-(1+j)) (1+j) dp (by omega) first
      · rwa [show i-(1+j)+(1+j)=i by omega]
      · rwa [show i-(1+j)+2*(1+j)=i+1+j by omega]

theorem complete {f w} (free : NoAP f w) (n i left blocked k : Nat) (lim : i+n ≤ w)
    (behind : Behind f i left) (ban : Blocked f w i blocked)
    (bound : k ≤ tally f i n) : go n left blocked k = true := by
  induction n generalizing i left blocked k with
  | zero =>
    simp only [tally] at bound
    simp [go,show k=0 by omega]
  | succ n ih =>
    cases k with
    | zero => simp [go]
    | succ k =>
      have cap := tally_le f i (n+1)
      have room : ¬ n+1 < k+1 := by omega
      rw [go]
      simp only [if_neg (Nat.succ_ne_zero _),if_neg room,Nat.add_sub_cancel,Bool.or_eq_true]
      cases col : f i with
      | false =>
        left
        apply ih (i+1) _ _ _ (by omega) (behind_shift behind) (blocked_shift ban)
        simpa [tally,col] using bound
      | true =>
        right
        rw [Bool.and_eq_true]
        constructor
        · cases z : blocked.testBit 0 with
          | false => rfl
          | true =>
            have blue := ban 0 (by omega) z
            simp [col] at blue
        · apply ih (i+1) _ _ _ (by omega) (behind_select behind col) (blocked_select free ban behind col)
          simp [tally,col] at bound
          omega

theorem upper_of_empty {w k : Nat} (h : go w 0 0 (k+1) = false)
    (f : Nat → Bool) (free : NoAP f w) : tally f 0 w ≤ k := by
  apply Classical.byContradiction
  intro no
  have accepted := complete free w 0 0 0 (k+1) (by omega) (by intro j hj; simp at hj)
    (by intro j _ hj; simp at hj) (by omega)
  rw [h] at accepted
  contradiction

/-- Select an exact first-block quota before searching the 23-cell suffix. -/
def front (right : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, left, blocked, k => if k = 0 then go 23 left blocked right else false
  | n+1, left, blocked, 0 => front right n (left <<< 1) (blocked >>> 1) 0
  | n+1, left, blocked, k+1 =>
    if n+1 < k+1 then false else
      front right n (left <<< 1) (blocked >>> 1) (k+1) ||
        (!blocked.testBit 0 && front right n ((left <<< 1) ||| 2) ((blocked ||| left) >>> 1) k)

theorem fronts {f w} (free : NoAP f w) (right n i left blocked k : Nat)
    (lim : i+n+23 ≤ w) (behind : Behind f i left) (ban : Blocked f w i blocked)
    (bound : k ≤ tally f i n) (suffix : right ≤ tally f (i+n) 23) :
    front right n left blocked k = true := by
  induction n generalizing i left blocked k with
  | zero =>
    simp only [tally] at bound
    have zero : k=0 := by omega
    simp only [zero,front,if_true]
    exact complete free 23 i left blocked right (by omega) behind ban (by simpa using suffix)
  | succ n ih =>
    have endp : i+1+n=i+(n+1) := by omega
    have rest : right ≤ tally f (i+1+n) 23 := by rwa [endp]
    cases k with
    | zero =>
      rw [front]
      exact ih (i+1) _ _ 0 (by omega) (behind_shift behind) (blocked_shift ban) (by omega) rest
    | succ k =>
      have cap := tally_le f i (n+1)
      have room : ¬ n+1 < k+1 := by omega
      rw [front,if_neg room,Bool.or_eq_true]
      cases col : f i with
      | false =>
        left
        apply ih (i+1) _ _ _ (by omega) (behind_shift behind) (blocked_shift ban) _ rest
        simpa [tally,col] using bound
      | true =>
        right
        rw [Bool.and_eq_true]
        constructor
        · cases z : blocked.testBit 0 with
          | false => rfl
          | true =>
            have blue := ban 0 (by omega) z
            simp [col] at blue
        · apply ih (i+1) _ _ _ (by omega) (behind_select behind col) (blocked_select free ban behind col) _ rest
          simp [tally,col] at bound
          omega

theorem pair_join (n left blocked k : Nat)
    (s : front 8 n (left <<< 1) (blocked >>> 1) (k+1) = false)
    (t : front 8 n ((left <<< 1) ||| 2) ((blocked ||| left) >>> 1) k = false) :
    front 8 (n+1) left blocked (k+1) = false := by
  rw [front]
  simp [s,t]

theorem pair_blocked (n left blocked k : Nat) (bit : blocked.testBit 0 = true)
    (s : front 8 n (left <<< 1) (blocked >>> 1) (k+1) = false) :
    front 8 (n+1) left blocked (k+1) = false := by
  rw [front]
  simp [s,bit]

theorem eliminates_pair {f : Nat → Bool} (free : NoAP f 46)
    (checked : front 8 23 0 0 9 = false)
    (left : 9 ≤ tally f 0 23) (right : 8 ≤ tally f 23 23) : False := by
  have ok := fronts free 8 23 0 0 0 9 (by decide) (by intro j h; simp at h)
    (by intro j _ h;simp at h) left right
  exact Bool.noConfusion (checked.symm.trans ok)

end Green17Upper.Fast

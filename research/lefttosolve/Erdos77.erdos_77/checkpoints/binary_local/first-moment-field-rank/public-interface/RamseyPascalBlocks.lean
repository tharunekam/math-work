module
prelude
public import Init.Omega
public import Init.Data.AC
public import Init.Data.Nat.Lemmas

@[expose] public section

namespace Erdos77Pascal

/-- The natural-valued coefficients of a Pascal triangle. -/
structure Triangle where
  c : Nat → Nat → Nat
  bottom : ∀ n, c n 0 = 1
  empty : ∀ s, c 0 (s+1) = 0
  step : ∀ n s, c (n+1) (s+1) = c n s + c n (s+1)

private theorem up (P : Triangle) (n s : Nat) : P.c n s ≤ P.c (n+1) s := by
  cases s with
  | zero => simp only [P.bottom, Nat.le_refl]
  | succ s => rw [P.step]; omega

theorem order_mono (P : Triangle) {n m : Nat} (hnm : n ≤ m) (s : Nat) :
    P.c n s ≤ P.c m s := by
  cases Nat.exists_eq_add_of_le hnm with
  | intro j eq =>
    subst m
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih => exact Nat.le_trans (ih (by omega)) (up P (n+j) s)

theorem two_blocks (P : Triangle) (n r m s : Nat) :
    P.c n r * P.c m s ≤ P.c (n+m) (r+s) := by
  induction m generalizing s with
  | zero =>
    cases s with
    | zero => simp only [P.bottom, Nat.mul_one, Nat.add_zero, Nat.le_refl]
    | succ s => rw [P.empty, Nat.mul_zero]; exact Nat.zero_le _
  | succ m ih =>
    cases s with
    | zero =>
      simp only [P.bottom, Nat.mul_one, Nat.add_zero]
      exact order_mono P (by omega) r
    | succ s =>
      change P.c n r * P.c (m+1) (s+1) ≤ P.c ((n+m)+1) ((r+s)+1)
      rw [P.step m s, P.step (n+m) (r+s), Nat.mul_add]
      exact Nat.add_le_add (ih s) (ih (s+1))

/-- Each chosen position has two lifts into the doubled ground set. -/
theorem two_lifts (P : Triangle) (n r : Nat) :
    2^r * P.c n r ≤ P.c (2*n) r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.le_refl]
    | succ r => simp only [P.empty, Nat.mul_zero, Nat.zero_le]
  | succ n ih =>
    cases r with
    | zero => simp only [P.bottom, Nat.pow_zero, Nat.one_mul, Nat.le_refl]
    | succ r =>
      have extra : 2*P.c (2*n) r + P.c (2*n) (r+1) ≤ P.c (2*(n+1)) (r+1) := by
        rw [show 2*(n+1) = (2*n+1)+1 by omega, P.step (2*n+1) r, P.step (2*n) r]
        have h := up P (2*n) r
        omega
      calc
        _ = 2*(2^r * P.c n r) + 2^(r+1)*P.c n (r+1) := by
          rw [P.step, Nat.mul_add, Nat.pow_succ]
          ac_rfl
        _ ≤ 2*P.c (2*n) r + P.c (2*n) (r+1) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 (ih r)) (ih (r+1))
        _ ≤ _ := extra

/-- A slope lower bound at the desired surviving order makes every subsequent
starting order fail the unmodified first-moment alteration criterion. -/
theorem strict_alteration_failure (P : Triangle) (m r budget : Nat)
    (positive : 0 < P.c m (r+1)) (slope : budget ≤ 2*P.c m r)
    (n : Nat) (hn : m ≤ n) : (n-m)*budget < 2*P.c n (r+1) := by
  have h : ∀ j, j*budget < 2*P.c (m+j) (r+1) := by
    intro j
    induction j with
    | zero => simpa only [Nat.zero_mul, Nat.add_zero] using (show 0 < 2*P.c m (r+1) by omega)
    | succ j ih =>
      have slope' := Nat.le_trans slope (Nat.mul_le_mul_left 2 (order_mono P (show m ≤ m+j by omega) r))
      change (j+1)*budget < 2*P.c ((m+j)+1) (r+1)
      rw [Nat.succ_mul, P.step, Nat.mul_add]
      omega
  cases Nat.exists_eq_add_of_le hn with
  | intro j eq =>
    subst n
    simpa only [Nat.add_sub_cancel_left] using h j

end Erdos77Pascal

#print axioms Erdos77Pascal.order_mono
#print axioms Erdos77Pascal.two_blocks
#print axioms Erdos77Pascal.two_lifts
#print axioms Erdos77Pascal.strict_alteration_failure

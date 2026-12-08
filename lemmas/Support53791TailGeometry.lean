module
prelude
public import Init.Data.AC
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Lemmas
public import Init.Tactics
public import Init.TacticsExtra
public import Init.RCases
public import Init.Omega

public section

namespace Erdos1052.Support53791.Tail

/-- A finite selection of exponents in increasing order, with gaps allowed. -/
def From (index : α → Nat) (n : Nat) : List α → Prop
  | [] => True
  | x :: xs => n ≤ index x ∧ From index (index x+1) xs

theorem from_mem {key : α → Nat} {n : Nat} {xs : List α}
    (o : From key n xs) (x : α) (mem : x ∈ xs) : n ≤ key x := by
  induction xs generalizing n with
  | nil => simp at mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with e|h
    · cases e; exact o.1
    · exact Nat.le_trans o.1 (Nat.le_trans (Nat.le_succ _) (ih o.2 h))

def total (f : α → Nat) (xs : List α) := (xs.map f).sum

/-- A finite geometric bound with missing exponents. Every denominator in the
list is at least `floor`; adjacent exponents need only increase. -/
theorem geometric {R s floor K n : Nat} (hR : 1 ≤ R)
    {index weight : α → Nat} {xs : List α} (order : From index n xs)
    (low : ∀ x ∈ xs, floor ≤ s*R^index x)
    (cap : ∀ x ∈ xs, (s*R^index x)*weight x ≤ K) :
    ((R-1)*floor)*total weight xs ≤ R*K := by
  induction xs generalizing n floor with
  | nil => simp [total]
  | cons x xs ih =>
    let d := s*R^index x
    have next (y : α) (hy : y ∈ xs) : R*d ≤ s*R^index y := by
      have e := Nat.pow_le_pow_right hR (from_mem order.2 y hy)
      calc
        _ = s*R^(index x+1) := by dsimp [d]; rw [Nat.pow_succ]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ e
    have tail := ih order.2 next (fun y hy => cap y (List.mem_cons_of_mem _ hy))
    have reduced : ((R-1)*d)*total weight xs ≤ K := by
      apply Nat.le_of_mul_le_mul_left (c:=R) _ hR
      calc
        _ = ((R-1)*(R*d))*total weight xs := by ac_rfl
        _ ≤ _ := tail
    have first := cap x (by simp)
    have bound := low x (by simp)
    change ((R-1)*floor)*(weight x+total weight xs) ≤ R*K
    calc
      _ ≤ ((R-1)*d)*(weight x+total weight xs) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bound)
      _ = (R-1)*(d*weight x) + ((R-1)*d)*total weight xs := by rw [Nat.mul_add]; ac_rfl
      _ ≤ (R-1)*K+K := Nat.add_le_add (Nat.mul_le_mul_left _ first) reduced
      _ = R*K := by
        have h : R-1+1 = R := by omega
        rw [← Nat.add_one_mul, h]

end Erdos1052.Support53791.Tail

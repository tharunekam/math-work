import ExactSlotAverage

namespace Kakeya711.Sharp
open Kakeya711.Translation Kakeya711.ExactSlot

private theorem sumLe (f g : Nat → Nat) (n : Nat) (h : ∀ i, i<n → f i≤g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

private theorem sumEq (f g : Nat → Nat) (n : Nat) (h : ∀ i, i<n → f i=g i) :
    total f n = total g n :=
  Nat.le_antisymm (sumLe _ _ _ (fun i h' => Nat.le_of_eq (h i h')))
    (sumLe _ _ _ (fun i h' => Nat.le_of_eq (h i h').symm))

private theorem sumConst (a n : Nat) : total (fun _ => a) n=n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Nat.succ_mul]

private theorem sumAdd (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i+g i) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total]; omega

private theorem doubleCount (f : Nat → Nat → Nat) (m n : Nat) :
    total (fun i => total (f i) n) m = total (fun t => total (fun i => f i t) m) n := by
  induction m with
  | zero =>
    change 0=total (fun _ => 0) n
    simpa using (sumConst 0 n).symm
  | succ m ih =>
    change total (fun i => total (f i) n) m + total (f m) n =
      total (fun t => total (fun i => f i t) m + f m t) n
    rw [sumAdd,ih]

private theorem sumMul (a : Nat) (f : Nat → Nat) (n : Nat) :
    total (fun i => a*f i) n = a*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Nat.mul_add]

/-- With every covered prime retained, count all pairs of multipliers and
prime directions. The middle hypothesis is the capacity supplied by matching
for each shift independently. Substituting L=q-1, rows=#P, s=#D, size=#A
gives q * #P * #D ≤ (q-1) * H * #A. -/
theorem deterministicAffineCount (q H L rows s size : Nat) (hq : 0<q)
    (active : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (frequency : ∀ i, i<rows → total (fun l => if active l i then 1 else 0) L=s)
    (capacity : ∀ l, l<L → ∀ t, t<q →
      total (fun i => if active l i then 1 else 0) rows ≤
      total (fun y => total (fun i => if (a l i+t)%q=y%q then 1 else 0) size) H) :
    q*(rows*s) ≤ L*(H*size) := by
  let inc (l i : Nat) := if active l i then 1 else 0
  let cover (l : Nat) := total (inc l) rows
  have allInc : total cover L=rows*s :=
    (doubleCount inc L rows).trans ((sumEq _ _ rows frequency).trans (sumConst s rows))
  have each : ∀ l, l<L → q*cover l≤H*size := by
    intro l hl
    calc
      q*cover l = total (fun _ => cover l) q := (sumConst _ _).symm
      _ ≤ _ := sumLe _ _ q (capacity l hl)
      _ = H*size := exactSlotCapacity H q size hq (a l)
  calc
    q*(rows*s) = q*total cover L := by rw [allInc]
    _ = total (fun l => q*cover l) L := (sumMul q cover L).symm
    _ ≤ total (fun _ => H*size) L := sumLe _ _ L each
    _ = L*(H*size) := sumConst _ _

end Kakeya711.Sharp

#print axioms Kakeya711.Sharp.deterministicAffineCount

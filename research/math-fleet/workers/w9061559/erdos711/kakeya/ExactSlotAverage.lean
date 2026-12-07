import TranslationAverage

namespace Kakeya711.ExactSlot
open Kakeya711.Translation

private theorem congrSum (f g : Nat → Nat) (n : Nat) (h : ∀ i, i<n → f i=g i) :
    total f n=total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun i hi => h i (by omega)),h n (by omega)]

private theorem addSum (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i+g i) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total]; omega

private theorem constSum (a n : Nat) : total (fun _ => a) n=n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Nat.succ_mul]

private theorem swapSum (f : Nat → Nat → Nat) (m n : Nat) :
    total (fun i => total (f i) n) m = total (fun t => total (fun i => f i t) m) n := by
  induction m with
  | zero =>
    change 0 = total (fun _ => 0) n
    simpa using (constSum 0 n).symm
  | succ m ih =>
    change total (fun i => total (f i) n) m + total (f m) n =
      total (fun t => total (fun i => f i t) m + f m t) n
    rw [addSum,ih]

private theorem uniqueShift (a v q : Nat) (hv : v<q) :
    total (fun t => if (a+t)%q=v then 1 else 0) q=1 := by
  let atMost (t : Nat) := if (a+t)%q<v+1 then 1 else 0
  let smaller (t : Nat) := if (a+t)%q<v then 1 else 0
  let same (t : Nat) := if (a+t)%q=v then 1 else 0
  have decomp : ∀ t, t<q → atMost t=smaller t+same t := by
    intro t _
    unfold atMost smaller same
    split <;> split <;> split <;> omega
  have h := congrSum atMost (fun t => smaller t+same t) q decomp
  rw [addSum] at h
  have small : total smaller q=v := favorable q v a (by omega)
  have large : total atMost q=v+1 := favorable q (v+1) a (by omega)
  change total same q=1
  omega

/-- The sum, over all translations of residues modulo q, of the number of
occupied slots among 0 through H-1. A distinct enumeration a of the set
makes this the sum of actual slot capacities. The identity also holds with
multiplicities for repeated entries. -/
theorem exactSlotCapacity (H q size : Nat) (hq : 0<q) (a : Nat → Nat) :
    total (fun t => total (fun y => total
      (fun i => if (a i+t)%q = y%q then 1 else 0) size) H) q = H*size := by
  let indicator (t y i : Nat) := if (a i+t)%q=y%q then 1 else 0
  let hits (t y : Nat) := total (indicator t y) size
  have perSlot : ∀ y, y<H → total (fun t => hits t y) q=size := by
    intro y _
    have exch := swapSum (fun t i => indicator t y i) q size
    have uniq := congrSum (fun i => total (fun t => indicator t y i) q) (fun _ => 1) size
      (fun i _ => uniqueShift (a i) (y%q) q (Nat.mod_lt _ hq))
    exact exch.trans (uniq.trans (by simp [constSum]))
  exact (swapSum hits q H).trans ((congrSum _ _ H perSlot).trans (constSum size H))

end Kakeya711.ExactSlot

#print axioms Kakeya711.ExactSlot.exactSlotCapacity

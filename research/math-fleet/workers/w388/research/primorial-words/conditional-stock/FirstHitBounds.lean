prelude
import ConditionalStockSupport
import Init.Data.AC

namespace W388ConditionalStock

/-- Count assignments of distinct first-hit rows to the remaining labels. A non-hit row
    keeps the fixed alphabet specified by deduction, independent of the realized past. -/
def injectionFrames (deduction : Nat) : Nat → List Nat → Nat
  | n, [] => if n=0 then 1 else 0
  | n, d::ds => (d-deduction)*injectionFrames deduction n ds +
    n*injectionFrames deduction (n-1) ds

/-- The genuine preprotected residue history count lies between two counts of
    labelled first-hit injections with constant non-hit alphabet deductions. -/
theorem firstHitBounds (rows : List Nat) (s n maxSites : Nat) (cap : s+n≤maxSites) :
    injectionFrames maxSites n rows ≤ emptyHistories n (rows.map (fun d => d-s)) ∧
    emptyHistories n (rows.map (fun d => d-s)) ≤ injectionFrames 0 n rows := by
  induction rows generalizing n with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons d ds ih =>
    have keep := ih n cap
    have hit := ih (n-1) (by omega)
    have small : d-maxSites≤d-s-n := by omega
    have large : d-s-n≤d-0 := by omega
    change (d-maxSites)*injectionFrames maxSites n ds + n*injectionFrames maxSites (n-1) ds ≤
      (d-s-n)*emptyHistories n (ds.map (fun u => u-s)) +
      n*emptyHistories (n-1) (ds.map (fun u => u-s)) ∧
      (d-s-n)*emptyHistories n (ds.map (fun u => u-s)) +
      n*emptyHistories (n-1) (ds.map (fun u => u-s)) ≤
      (d-0)*injectionFrames 0 n ds + n*injectionFrames 0 (n-1) ds
    exact ⟨Nat.add_le_add (Nat.mul_le_mul small keep.1) (Nat.mul_le_mul_left n hit.1),
      Nat.add_le_add (Nat.mul_le_mul large keep.2) (Nat.mul_le_mul_left n hit.2)⟩

/-- Coefficient of X^n in the product of (d−deduction+X) over the rows. -/
def firstHitCoefficient (deduction : Nat) : Nat → List Nat → Nat
  | n, [] => if n=0 then 1 else 0
  | 0, d::ds => (d-deduction)*firstHitCoefficient deduction 0 ds
  | n+1, d::ds => (d-deduction)*firstHitCoefficient deduction (n+1) ds +
    firstHitCoefficient deduction n ds

def firstHitFactorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*firstHitFactorial n

/-- Each unordered set of designated rows admits exactly n! orders of the death labels. -/
theorem injectionFrames_eq (rows : List Nat) (deduction n : Nat) :
    injectionFrames deduction n rows=firstHitFactorial n*firstHitCoefficient deduction n rows := by
  induction rows generalizing n with
  | nil => cases n <;> simp [injectionFrames,firstHitCoefficient,firstHitFactorial]
  | cons d ds ih =>
    cases n with
    | zero => simp [injectionFrames,firstHitCoefficient,firstHitFactorial,ih]
    | succ n =>
      simp only [injectionFrames,firstHitCoefficient,Nat.succ_sub_one,ih,firstHitFactorial,Nat.mul_add]
      ac_rfl

#print axioms firstHitBounds
#print axioms injectionFrames_eq

end W388ConditionalStock

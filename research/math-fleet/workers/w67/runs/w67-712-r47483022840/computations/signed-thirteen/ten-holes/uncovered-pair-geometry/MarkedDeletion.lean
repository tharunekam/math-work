prelude
import FleetHelpers.MarkedCore
import Init.Data.List.Nat.Range

namespace FleetHelpers.MarkedDeletion

open FleetHelpers.MarkedCore

def sumBy {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumBy f xs

private theorem zeroSum {α : Type} (xs : List α) : sumBy (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simpa [sumBy] using ih

private theorem sumAdd {α : Type} (f g : α → Nat) (xs : List α) :
    sumBy (fun x => f x + g x) xs = sumBy f xs + sumBy g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumBy, ih]; omega

private theorem swapSums {α β : Type} (f : α → β → Nat) (as : List α) (bs : List β) :
    sumBy (fun a => sumBy (f a) bs) as = sumBy (fun b => sumBy (fun a => f a b) as) bs := by
  induction as with
  | nil => exact (zeroSum bs).symm
  | cons a as ih =>
    simp only [sumBy]
    rw [sumAdd, ih]

theorem sumEqual {α : Type} (f g : α → Nat) (xs : List α)
    (eq : ∀ x ∈ xs, f x = g x) : sumBy f xs = sumBy g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have a := eq x (by simp)
    have b := ih (fun i hi => eq i (List.mem_cons_of_mem x hi))
    simp [sumBy, a, b]

private theorem sumScale {α : Type} (d : Nat) (f : α → Nat) (xs : List α) :
    sumBy (fun i => d*f i) xs = d*sumBy f xs := by
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih => simp [sumBy, ih, Nat.mul_add]

theorem boundedSum {α : Type} (f : α → Nat) (xs : List α) (cap : Nat)
    (bound : ∀ x ∈ xs, f x ≤ cap) : sumBy f xs ≤ xs.length*cap := by
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih =>
    have a := bound x (by simp)
    have b := ih (fun y hy => bound y (List.mem_cons_of_mem x hy))
    simp only [sumBy, List.length_cons, Nat.succ_mul]
    omega

def indicator (p : Nat → Bool) (t : Nat) : Nat := if p t then 1 else 0
def absence (v t : Nat) : Nat := if (t &&& (1 <<< v)) == 0 then 1 else 0
def survives (p : Nat → Bool) (v t : Nat) : Nat := indicator p t * absence v t

def edgeCount (n : Nat) (p : Nat → Bool) : Nat := sumBy (indicator p) (masks n 3)
def deletion (n : Nat) (p : Nat → Bool) (v : Nat) : Nat := sumBy (survives p v) (masks n 3)

def uniform (n : Nat) (vs : List Nat) : Bool :=
  every (fun t => sumBy (fun v => absence v t) vs == n-3) (masks n 3)

theorem fullDeletionSum (n : Nat) (vs : List Nat) (p : Nat → Bool)
    (geom : uniform n vs = true) :
    sumBy (deletion n p) vs = (n-3)*edgeCount n p := by
  unfold deletion edgeCount
  rw [swapSums]
  rw [←sumScale]
  apply sumEqual
  intro t ht
  have num : sumBy (fun v => absence v t) vs = n-3 := by simpa using everyMem geom ht
  calc
    sumBy (fun v => survives p v t) vs = indicator p t * sumBy (fun v => absence v t) vs :=
      sumScale (indicator p t) (fun v => absence v t) vs
    _ = (n-3)*indicator p t := by rw [num, Nat.mul_comm]

def outside9 : List Nat := [2,3,4,5,6,7,8]
def outside10 : List Nat := [2,3,4,5,6,7,8,9]
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem uniform9 : uniform 9 (0::1::outside9) = true := by decide +kernel
theorem uniform10 : uniform 10 (0::1::outside10) = true := by decide +kernel

theorem nineUpper (p : Nat → Bool)
    (a : deletion 9 p 0≤36) (b : deletion 9 p 1≤36)
    (outside : ∀ v∈outside9, deletion 9 p v≤34) : edgeCount 9 p ≤ 51 := by
  have total := fullDeletionSum 9 _ p uniform9
  have bound := boundedSum _ outside9 34 outside
  change sumBy (deletion 9 p) outside9 ≤ 7*34 at bound
  change deletion 9 p 0 + (deletion 9 p 1+sumBy (deletion 9 p) outside9)=6*edgeCount 9 p at total
  omega

theorem nineParent (p : Nat → Bool) (mass : 51≤edgeCount 9 p)
    (a : deletion 9 p 0≤36) (b : deletion 9 p 1≤36) :
    ∃ v∈outside9, 34≤deletion 9 p v := by
  by_cases good : ∃ v∈outside9, 34≤deletion 9 p v
  · exact good
  exfalso
  have small (v) (h:v∈outside9) : deletion 9 p v≤33 := by
    by_cases high : 34≤deletion 9 p v
    · exact False.elim (good ⟨v,h,high⟩)
    · omega
  have constraint := boundedSum _ outside9 33 small
  change sumBy (deletion 9 p) outside9 ≤ 7*33 at constraint
  have total := fullDeletionSum 9 _ p uniform9
  change deletion 9 p 0+(deletion 9 p 1+sumBy (deletion 9 p) outside9)=6*edgeCount 9 p at total
  omega

theorem tenUpper (p : Nat → Bool)
    (a : deletion 10 p 0≤54) (b : deletion 10 p 1≤54)
    (outside : ∀ v∈outside10, deletion 10 p v≤51) : edgeCount 10 p ≤ 73 := by
  have total := fullDeletionSum 10 _ p uniform10
  have bound := boundedSum _ outside10 51 outside
  change sumBy (deletion 10 p) outside10 ≤ 8*51 at bound
  change deletion 10 p 0+(deletion 10 p 1+sumBy (deletion 10 p) outside10)=7*edgeCount 10 p at total
  omega

theorem tenParent (p : Nat → Bool) (mass : 73≤edgeCount 10 p)
    (a : deletion 10 p 0≤54) (b : deletion 10 p 1≤54) :
    ∃ v∈outside10, 51≤deletion 10 p v := by
  by_cases good : ∃ v∈outside10, 51≤deletion 10 p v
  · exact good
  exfalso
  have small (v) (h:v∈outside10) : deletion 10 p v≤50 := by
    by_cases high : 51≤deletion 10 p v
    · exact False.elim (good ⟨v,h,high⟩)
    · omega
  have constraint := boundedSum _ outside10 50 small
  change sumBy (deletion 10 p) outside10 ≤ 8*50 at constraint
  have total := fullDeletionSum 10 _ p uniform10
  change deletion 10 p 0+(deletion 10 p 1+sumBy (deletion 10 p) outside10)=7*edgeCount 10 p at total
  omega

#print axioms fullDeletionSum
#print axioms nineParent
#print axioms tenParent
end FleetHelpers.MarkedDeletion

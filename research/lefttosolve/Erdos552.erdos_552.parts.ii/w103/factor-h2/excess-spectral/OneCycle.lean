import LeaveMatrix

/-! An odd-order graph's zero-codegree leave cannot be a single cycle when its
regular degree is at least three. Coordinates give the cyclic ordering. -/
namespace Ramsey552.OneCycle
open EdgePentagons RegularOrders PrimeFiber HostDeletion LeaveMatrix

def CyclicLeave {n : Nat} (pos : 0<n) (G : Graph (Fin n)) : Prop :=
  ∀ x : Int, ∀ z : Fin n, Leave G (residue pos x) z ↔
    z=residue pos (x+1) ∨ z=residue pos (x-1)

private theorem distinct {n : Nat} (large : 3≤n) (x : Int) :
    residue (by omega : 0<n) (x+1)≠residue (by omega : 0<n) (x-1) := by
  intro eq
  have wrap (y : Int) : ((residue (by omega : 0<n) y).val:Int)=y%n :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have e : (x+1)%n=(x-1)%n := by rw [←wrap,←wrap,eq]
  have h := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e
  rw [show x+1-(x-1)=2 by omega,Int.emod_eq_of_lt (by decide) (by omega)] at h
  contradiction

private theorem eval_row {n : Nat} (large : 3≤n) (G : Graph (Fin n))
    (cycle : CyclicLeave (by omega) G) (x : Int) (f : Fin n → Int) :
    sumF (fun z=>entry G (residue (by omega) x) z*f z)=
      f (residue (by omega) (x+1))+f (residue (by omega) (x-1)) := by
  classical
  let a := residue (by omega : 0<n) (x+1)
  let b := residue (by omega : 0<n) (x-1)
  have sep : a≠b := distinct large x
  have tr (z : Fin n) : entry G (residue (by omega) x) z*f z=
      (if z=a then f a else 0)+(if z=b then f b else 0) := by
    unfold entry
    rw [cycle]
    by_cases ea : z=a <;> by_cases eb : z=b <;> simp_all [a,b]
  simp only [tr,sum_add,marker]
  rfl

/-- Existence of a cyclic labeling for the actual zero-codegree pairs rules out
every regular degree greater than two when the number of vertices is odd. -/
theorem degree_bound {n k : Nat} (large : 3≤n) (odd : n%2=1) (G : Graph (Fin n))
    (reg : Degree G k) (cycle : CyclicLeave (by omega) G) : k≤2 := by
  let pos : 0<n := by omega
  apply CyclicDegree.degree_bound pos odd G reg
  intro x y
  let u := residue pos x
  let v := residue pos y
  have comm := commute G reg u v
  unfold mul at comm
  have tr (z : Fin n) : inc G u z*entry G z v=entry G v z*inc G u z := by
    have e : entry G z v=entry G v z := by unfold entry;rw [leave_sym G z v]
    rw [e,Int.mul_comm]
  simp only [tr] at comm
  change sumF (fun z => entry G (residue pos y) z * inc G u z) =
    sumF (fun z => entry G (residue pos x) z * inc G z v) at comm
  rw [eval_row large G cycle y (fun z=>inc G u z),
    eval_row large G cycle x (fun z=>inc G z v)] at comm
  exact comm.symm

#print axioms degree_bound
end Ramsey552.OneCycle

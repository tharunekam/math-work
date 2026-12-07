prelude
import DensePrefixBound
import Init.Data.AC

namespace Erdos39.SharedWindowBudget

open DenseWindowMoments PeakExtension

/-- The concatenation contains all pairs internal to each part, as well as
the cross-pairs whose nonnegative weights can be omitted. -/
theorem pairWeight_append (r : Nat) (xs ys : List Nat) :
    pairWeight r xs+pairWeight r ys≤pairWeight r (xs++ys) := by
  induction xs with
  | nil => simp [pairWeight]
  | cons x xs ih =>
    simp only [List.cons_append,pairWeight]
    have splitSum (f : Nat → Nat) : total (xs++ys) f=total xs f+total ys f := by
      simp only [total,List.map_append,List.sum_append]
    rw [splitSum]
    omega

private theorem combine {r m n s b u v : Nat} (hr : 0<r)
    (first : (s*r)*(s*r)≤m*(s*r+2*u))
    (second : (b*r)*(b*r)≤n*(b*r+2*v))
    (common : 2*u+2*v≤r*(r-1)) :
    r*n*(s*s)+r*m*(b*b)≤m*n*(r-1+s+b) := by
  apply Nat.le_of_mul_le_mul_left (c:=r) _ hr
  calc
    r*(r*n*(s*s)+r*m*(b*b)) =
        n*((s*r)*(s*r))+m*((b*r)*(b*r)) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ n*(m*(s*r+2*u))+m*(n*(b*r+2*v)) :=
      Nat.add_le_add (Nat.mul_le_mul_left n first) (Nat.mul_le_mul_left m second)
    _ = (m*n)*((s+b)*r+(2*u+2*v)) := by
      simp only [Nat.mul_add,Nat.add_mul]
      ac_rfl
    _ ≤ (m*n)*((s+b)*r+r*(r-1)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left common _)
    _ = r*(m*n*(r-1+s+b)) := by
      simp only [Nat.mul_add,Nat.add_mul]
      ac_rfl

/-- Two disjoint lists of marks from the same Sidon set consume a shared
difference budget. The containing intervals may overlap and start anywhere.
Writing r=2h, m=M+r-1, n=N+r-1 gives the division-free two-interval bound. -/
theorem two_interval {A : Nat → Prop} (rule : Ruler A) (old fresh : List Nat)
    (M N startOld startFresh h : Nat) (hh : 0<h)
    (distinct : (old++fresh).Nodup) (inside : ∀ x∈old++fresh, A x)
    (oldInterval : ∀ x∈old, startOld≤x ∧ x<startOld+M)
    (newInterval : ∀ x∈fresh, startFresh≤x ∧ x<startFresh+N) :
    let r := 2*h
    let m := M+r-1
    let n := N+r-1
    r*n*(old.length*old.length)+r*m*(fresh.length*fresh.length)≤
      m*n*(r-1+old.length+fresh.length) := by
  let r := 2*h
  have extend := pairWeight_append r old fresh
  have both := DensePrefixBound.packing rule (old++fresh) h distinct inside
  have one : 2*pairWeight r (old++fresh)≤r*(r-1) := by
    change 2*pairWeight r (old++fresh)+r*_≤r*(r-1) at both
    omega
  have shared : 2*pairWeight r old+2*pairWeight r fresh≤r*(r-1) := by omega
  exact combine (r:=r) (by dsimp [r]; omega)
    (window_pair_bound_interval M r startOld old oldInterval)
    (window_pair_bound_interval N r startFresh fresh newInterval) shared

end Erdos39.SharedWindowBudget

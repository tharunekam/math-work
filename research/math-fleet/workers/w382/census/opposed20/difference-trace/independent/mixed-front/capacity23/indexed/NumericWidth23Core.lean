import Width23Core

namespace FourTermInterval.MaskCapacity.Width23
open FourTermInterval.GroupedMask

def costOK (m target : Nat) (p : List Nat) : Bool :=
  decide (p.sum=23) && p.all (fun n => decide (n≤20)) &&
    decide (cost FourTermInterval.MaskCapacity.Table20.cap m 0 p ≤ target)

def smaller (table : Nat → Nat) (m bit : Nat) : Bool :=
  let child := m ^^^ 2^bit
  decide (child<m ∧ table child ≤ table m)

def cell (table : Nat → Nat) (why : Nat → Option Row) (m : Nat) : Bool :=
  match why m with
  | none => partitions.any (costOK m (table m))
  | some (a,d) =>
    decide (0<d ∧ a+3*d<23) && smaller table m a && smaller table m (a+d) &&
      smaller table m (a+2*d) && smaller table m (a+3*d)

theorem numeric_oracle (table : Nat → Nat) (why : Nat → Option Row)
    (verified : ∀ m, m<2^23 → cell table why m = true) : Oracle 23 table := by
  intro m room
  change Local 23 m (table m)
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have ok := verified m room
    cases origin : why m with
    | none =>
      simp only [cell,origin] at ok
      obtain ⟨p,_,reason⟩ := List.any_eq_true.mp ok
      simp only [costOK,Bool.and_eq_true,decide_eq_true_eq] at reason
      intro s free included
      have small (n : Nat) (mem : n∈p) : n≤20 :=
        of_decide_eq_true (List.all_eq_true.mp reason.1.2 n mem)
      have b := partition_upper (word := m) FourTermInterval.MaskCapacity.Table20.upper
        free p 0 small (by omega) (fun j _ upper on => included j (by omega) on)
      rw [reason.1.1] at b
      exact Nat.le_trans b reason.2
    | some row =>
      obtain ⟨a,d⟩ := row
      simp only [cell,origin,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨geom,p0⟩,p1⟩,p2⟩,p3⟩ := ok
      have child (j : Nat) (h : smaller table m j=true) :
          Local 23 (m ^^^ 2^j) (table m) := by
        have both : (m ^^^ 2^j) < m ∧ table (m ^^^ 2^j) ≤ table m := of_decide_eq_true h
        have down := ih _ both.1 (Nat.lt_trans both.1 room)
        exact fun s f supported => Nat.le_trans (down s f supported) both.2
      exact by_progression geom.1 geom.2 (child _ p0) (child _ p1) (child _ p2) (child _ p3)

#print axioms numeric_oracle
end FourTermInterval.MaskCapacity.Width23

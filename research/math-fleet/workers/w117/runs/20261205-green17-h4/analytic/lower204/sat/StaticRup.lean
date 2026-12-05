import Std.Sat.CNF

/-! Reverse unit propagation using an immutable clause table. Each deduction can be checked independently. -/

namespace Green17StaticRup
open Std.Sat
abbrev Clause := CNF.Clause Nat

def conflict (falsified : Clause) : List Clause → Bool
  | [] => false
  | clause::rest =>
    match clause.filter (fun lit => !falsified.contains lit) with
    | [] => true
    | [lit] => conflict ((lit.1,!lit.2)::falsified) rest
    | _ => false

private theorem opposition (v b : Bool) (h : v=b) : v≠!b := by
  subst v
  cases b <;> decide

private theorem impossible (f : Nat → Bool) (ls : List Clause)
    (sat : ∀ c∈ls, c.eval f=true) (args : Clause)
    (false_args : ∀ l∈args, f l.1≠l.2) (run : conflict args ls = true) : False := by
  induction ls generalizing args with
  | nil => simp [conflict] at run
  | cons c cs ih =>
    obtain ⟨lit,mem,hval⟩ := List.any_eq_true.mp (sat c (.head _))
    have val : f lit.1=lit.2 := beq_iff_eq.mp hval
    have fresh : lit ∉ args := fun h => false_args lit h val
    have alive : lit ∈ c.filter (fun x => !args.contains x) :=
      List.mem_filter.mpr ⟨mem,by simpa using fresh⟩
    cases result : c.filter (fun x => !args.contains x) with
    | nil => rw [result] at alive;cases alive
    | cons x xs =>
      cases xs with
      | nil =>
        have same : lit=x := by rw [result] at alive;simpa using alive
        subst x
        apply ih (fun q h => sat q (.tail _ h)) ((lit.1,!lit.2)::args) _ (by simpa only [conflict,result] using run)
        intro y hy
        rcases List.mem_cons.mp hy with rfl | old
        · exact opposition _ _ val
        · exact false_args _ old
      | cons y ys => simp only [conflict,result,Bool.false_eq_true] at run

theorem justified (f : Nat → Bool) (c : Clause) (ls : List Clause)
    (sat : ∀ v∈ls, v.eval f=true) (checked : conflict c ls = true) : c.eval f=true := by
  apply List.any_eq_true.mpr
  apply Classical.byContradiction
  intro nohit
  apply impossible f ls sat c _ checked
  intro lit h agrees
  exact nohit ⟨lit,h,by simp [agrees]⟩

def verifiedStep (db : Nat → Clause) (hints : Nat → List Nat) (i : Nat) : Bool :=
  (hints i).all (fun j => decide (j<i)) && conflict (db i) ((hints i).map db)

theorem table_sound (db : Nat → Clause) (hints : Nat → List Nat) (first last : Nat)
    (f : Nat → Bool) (base : ∀ i, i<first → (db i).eval f=true)
    (steps : ∀ i, first≤i → i≤last → verifiedStep db hints i=true) (empty : db last=[]) : False := by
  have all : ∀ i, i≤last → (db i).eval f=true := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro le
      by_cases original : i<first
      · exact base i original
      · have checked := steps i (by omega) le
        rw [verifiedStep,Bool.and_eq_true] at checked
        apply justified f _ _ _ checked.2
        intro c hc
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
        have small := List.all_eq_true.mp checked.1 j hj
        have lt : j<i := of_decide_eq_true small
        exact ih j lt (by omega)
  have zero := all last (Nat.le_refl _)
  simp [empty] at zero

#print axioms justified
#print axioms table_sound
end Green17StaticRup

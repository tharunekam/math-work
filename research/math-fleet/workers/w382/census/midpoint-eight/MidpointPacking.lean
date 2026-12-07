import PhysicalChoices

namespace Erdos142Interval90.MidpointPacking
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
open Erdos142Interval90.PhysicalChoices

def grow (core : Nat) : List Nat → Nat
  | [] => core
  | j :: js => grow (core ||| 2^j) js

private theorem grow_present {s : Nat → Bool} (js : List Nat) (core : Nat)
    (base : RightContains s core) (on : ∀ j ∈ js, s (45+j) = true) :
    RightContains s (grow core js) := by
  induction js generalizing core with
  | nil => exact base
  | cons j js ih =>
    exact ih _ (add_right base (on j (by simp))) (fun k hk => on k (by simp [hk]))

def conflict (left core : Nat) (sites : List Nat) : Bool := !compatible left (grow core sites)

theorem absent_in_conflict {s : Nat → Bool} {left core : Nat}
    (free : Free s 90) (small : left < 2^45) (front : Contains s 45 left)
    (back : RightContains s core) (sites : List Nat) (bad : conflict left core sites = true) :
    ∃ j ∈ sites, s (45+j) = false := by
  by_contra h
  have allOn : ∀ j ∈ sites, s (45+j) = true := by
    intro j hj
    cases chosen : s (45+j) with
    | false => exact False.elim (h ⟨j,hj,chosen⟩)
    | true => rfl
  have live := compatible_of_present free small front (grow_present sites core back allOn)
  simp [conflict, live] at bad

def permitted (possible : Nat) (absent : List Nat) (i : Nat) : Bool :=
  possible.testBit i && decide (i ∉ absent)

def budgets (possible limit : Nat) : List (List Nat) → List Nat → Bool
  | [], absent => decide (count (permitted possible absent) 0 45 ≤ limit)
  | sites :: rows, absent => sites.all (fun j => budgets possible limit rows (j::absent))

private theorem count_mono (s t : Nat → Bool) (i n : Nat)
    (subset : ∀ j, i ≤ j → j < i+n → s j = true → t j = true) :
    count s i n ≤ count t i n := by
  induction n generalizing i with
  | zero => simp [count]
  | succ n ih =>
    have tail := ih (i+1) (fun j a b => subset j (by omega) (by omega))
    have head := subset i (Nat.le_refl _) (by omega)
    cases a : s i <;> cases b : t i <;> simp_all [count] <;> omega

private theorem budgets_sound {s : Nat → Bool} {possible limit : Nat}
    (may : ∀ i < 45, s (45+i) = true → possible.testBit i = true)
    (rows : List (List Nat)) (absent : List Nat)
    (missing : ∀ sites ∈ rows, ∃ j ∈ sites, s (45+j) = false)
    (already : ∀ j ∈ absent, s (45+j) = false)
    (ok : budgets possible limit rows absent = true) : count s 45 45 ≤ limit := by
  induction rows generalizing absent with
  | nil =>
    have upper := of_decide_eq_true ok
    have less : count (fun j => s (45+j)) 0 45 ≤ count (permitted possible absent) 0 45 := by
      apply count_mono
      intro j _ inside on
      have fixed := may j (by omega) on
      have keep : j ∉ absent := by
        intro dropped
        exact Bool.noConfusion ((already j dropped).symm.trans on)
      simp [permitted, fixed, keep]
    rw [count_translate, Nat.add_zero] at less
    exact Nat.le_trans less upper
  | cons sites rows ih =>
    obtain ⟨j, member, off⟩ := missing sites (by simp)
    apply ih (j::absent) (fun row h => missing row (by simp [h])) ?_
      (List.all_eq_true.mp ok j member)
    intro k hk
    rcases List.mem_cons.mp hk with eq | tail
    · simpa only [eq] using off
    · exact already k tail

/-- A progression in every listed group forces at least one more absent site.
The final budget checks every possible choice of absent sites in these groups. -/
theorem upper {s : Nat → Bool} {left core : Nat}
    (free : Free s 90) (small : left < 2^45) (front : Contains s 45 left)
    (back : RightContains s core) (possible limit : Nat)
    (rows : List (List Nat)) (absent : List Nat)
    (allowed : allowedCheck left core possible = true)
    (blocked : rows.all (conflict left core) = true)
    (already : ∀ j ∈ absent, s (45+j) = false)
    (budget : budgets possible limit rows absent = true) : count s 45 45 ≤ limit := by
  apply budgets_sound (possible := possible) ?_ rows absent ?_ already budget
  · intro j inside on
    have live := compatible_of_present free small front (add_right back on)
    have tested := List.all_eq_true.mp allowed j (List.mem_range.mpr inside)
    simpa only [live, Bool.not_true, Bool.or_false] using tested
  · intro group member
    exact absent_in_conflict free small front back group (List.all_eq_true.mp blocked group member)

#print axioms absent_in_conflict
#print axioms upper
end Erdos142Interval90.MidpointPacking

import TerminalFar

namespace Erdos142Interval90.RightFootprint
open FourTermInterval Erdos142Interval90.PhysicalDecision
open Erdos142Interval90.TerminalFar (check sound)

def CoreBound (core need : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → Known s (core <<< 45) → count s 67 23 < need

theorem core_of_check {core need : Nat} (positive : 0 < need) (tree : Certificate)
    (ok : check (need-1) (core <<< 45) 0 tree = true) : CoreBound core need := by
  intro s free held
  have h := sound free tree (need-1) (core <<< 45) 0 held (by simp) ok
  omega

theorem excluded_of_enough {core need : Nat} {s : Nat → Bool}
    (free : Free s 90) (enough : need ≤ count s 67 23)
    (checked : CoreBound core need) : ¬Known s (core <<< 45) := by
  intro held
  exact (Nat.not_lt_of_ge enough) (checked s free held)

abbrev CoreBank (rows : List (Nat × Nat)) : Prop :=
  ∀ r ∈ rows, CoreBound r.1 r.2

def acceptsCore (need : Nat) (entry : Nat × Certificate) : Bool :=
  decide (0 < need) && check (need-1) (entry.1 <<< 45) 0 entry.2

theorem bank_of_all {rows : List (Nat × Certificate)} {need : Nat}
    (ok : rows.all (acceptsCore need) = true) :
    CoreBank (rows.map (fun r => (r.1,need))) := by
  intro row mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  have one := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r hr)
  exact core_of_check (of_decide_eq_true one.1) r.2 one.2

theorem append_banks {a b : List (Nat × Nat)} (ha : CoreBank a) (hb : CoreBank b) :
    CoreBank (a++b) := by
  intro r mem
  rcases List.mem_append.mp mem with x | x
  · exact ha r x
  · exact hb r x

#print axioms core_of_check
end Erdos142Interval90.RightFootprint

import AnchoredMatrix
import TwentyScore

namespace Erdos142Interval90.FixedRightCore
open FourTermInterval FourTermInterval.Extrema FourTermInterval.AvailabilityCatalogue
open Erdos142Interval90.CrossingMatrix

/-- The retained points alone exclude twenty points in the opposite half. -/
def Excludes (core : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → mask s 45 45 &&& core = core → count s 0 45 ≤ 19

private def observation (s : Nat → Bool) : Encoding :=
  ⟨1, 1, fun j => if s (45+j) then 1 else 0⟩

def single : Encoding := ⟨1, 1, fun _ => 0⟩

/-- With an empty row list, the candidate bit is independent of the columns. -/
private theorem independent {width : Nat} (score : Nat → Nat → Nat → Nat)
    (rules : Nat → List (ForwardCapped.Rule width)) (e f : Encoding)
    (n prior banned need live : Nat) :
    possible score rules e (fun _ => []) n prior banned need live =
    possible score rules f (fun _ => []) n prior banned need live := by
  induction n generalizing prior banned need live with
  | zero => cases need <;> rfl
  | succ n ih =>
    cases need with
    | zero => rfl
    | succ k => simp only [possible, cuts, ih]

theorem of_search (rules : Nat → List (ForwardCapped.Rule 90))
    (initial : List (ForwardCapped.Rule 90)) (core : Nat) (bounded : core < 2^45)
    (checked : possible TwentyScore.weight rules single (fun _ => []) 45 (rightSeed core)
      (ForwardCapped.propagate (rightSeed core) initial 0) 20 1 = false) : Excludes core := by
  intro s free shared
  have represented : Represents (observation s).domain (observation s).column s := by
    refine ⟨0, show (1 : Nat).testBit 0 = true from rfl, ?_⟩
    intro j _
    change ((if s (45+j) then 1 else 0) : Nat).testBit 0 = s (45+j)
    cases s (45+j) <;> decide
  have known : possible TwentyScore.weight rules (observation s) (fun _ => []) 45 (rightSeed core)
      (ForwardCapped.propagate (rightSeed core) initial 0) 20 1 = false :=
    (independent TwentyScore.weight rules (observation s) single _ _ _ _ _).trans checked
  have result := upper_of_fixed free TwentyScore.weight TwentyScore.valid rules initial
    (observation s) (fun _ => []) represented core 20 bounded shared known
  omega

def All (cores : List Nat) : Prop := ∀ c ∈ cores, Excludes c

theorem all_append {a b : List Nat} (first : All a) (second : All b) : All (a++b) := by
  intro c member
  rcases List.mem_append.mp member with h | h
  · exact first c h
  · exact second c h

def containsCore (cores : List Nat) (word : Nat) : Bool :=
  cores.any (fun c => decide (word &&& c = c))

theorem bound_of_member {cores words : List Nat} (all : All cores)
    (checked : words.all (containsCore cores) = true)
    {s : Nat → Bool} (free : Free s 90) (member : mask s 45 45 ∈ words) : count s 0 45 ≤ 19 := by
  have hit := List.all_eq_true.mp checked _ member
  obtain ⟨c, present, included⟩ := List.any_eq_true.mp hit
  exact all c present s free (of_decide_eq_true included)

def BoundedWords (words : List Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → mask s 45 45 ∈ words → count s 0 45 ≤ 19

theorem bounded_of_core {core : Nat} {words : List Nat} (excluded : Excludes core)
    (contains : words.all (fun w => decide (w &&& core = core)) = true) : BoundedWords words := by
  intro s free member
  exact excluded s free (of_decide_eq_true (List.all_eq_true.mp contains _ member))

theorem bounded_append {a b : List Nat} (first : BoundedWords a) (second : BoundedWords b) :
    BoundedWords (a++b) := by
  intro s free member
  rcases List.mem_append.mp member with l | r
  · exact first s free l
  · exact second s free r

theorem bounded_subset {a b : List Nat} (checked : a.all (fun w => decide (w ∈ b)) = true)
    (bound : BoundedWords b) : BoundedWords a := by
  intro s free member
  exact bound s free (of_decide_eq_true (List.all_eq_true.mp checked _ member))

theorem whole {s : Nat → Bool} (left : count s 0 45 ≤ 19) (right : count s 45 45 ≤ 21) :
    count s 0 90 ≤ 40 := by
  have split : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega
end Erdos142Interval90.FixedRightCore

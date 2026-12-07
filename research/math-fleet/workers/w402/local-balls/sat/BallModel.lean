import UnitResolution

/-! The three kinds of clauses for a ten-slot graph ball. The first three labels
are the root and its two cubic neighbors. The remaining seven labels determine
21 possible edges. Every clause used by the certificate receives a graph witness. -/

namespace W402.BallModel

open UnitResolution

def frontier (triangle : Bool) : List Nat := if triangle then [3,4] else [3,4,5,6]

def slots : List Nat := [3,4,5,6,7,8,9]

def candidates (x : Nat) (excluded : List Nat) : List Nat :=
  slots.filter (fun y => decide (y ≠ x ∧ y ∉ excluded))

def edgeId (x y : Nat) : Nat :=
  let a := min x y
  let b := max x y
  (a-3)*(16-a)/2 + (b-a)

def stem (triangle : Bool) (p : Nat × Nat) : Bool :=
  let pair := (min p.1 p.2,max p.1 p.2)
  ([(0,1),(0,2)] ++ (if triangle then [(1,2),(1,3),(2,4)]
    else [(1,3),(1,4),(2,5),(2,6)])).contains pair

def internal (p : Nat × Nat) : Bool := decide (3 ≤ min p.1 p.2)

def edgeAt (triangle : Bool) (value : Nat → Bool) (p : Nat × Nat) : Bool :=
  if internal p then value (edgeId p.1 p.2) else stem triangle p

def ringEdges : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => (x :: xs).zip (xs ++ [x])

def positive (x y : Nat) : Literal := ⟨edgeId x y,true⟩
def negative (p : Nat × Nat) : Literal := ⟨edgeId p.1 p.2,false⟩

inductive Rule where
  | front (x omitted : Nat)
  | outer (x f omitted : Nat)
  | ring (vertices : List Nat)

def Rule.clause : Rule → Clause
  | .front x omitted => (candidates x [omitted]).map (positive x)
  | .outer x f omitted => negative (x,f) :: (candidates x [f,omitted]).map (positive x)
  | .ring vertices => ((ringEdges vertices).filter internal).map negative

def Rule.valid (triangle : Bool) : Rule → Bool
  | .front x _ => decide (x ∈ frontier triangle)
  | .outer x f _ => decide (x ∈ slots ∧ x ∉ frontier triangle ∧ f ∈ frontier triangle)
  | .ring vs => decide ((vs.length = 4 ∨ vs.length = 8) ∧ vs.Nodup) &&
      vs.all (fun x => decide (x < 10)) &&
      (ringEdges vs).all (fun pair => internal pair || stem triangle pair)

/-- The first two conditions say that a frontier vertex has two internal
neighbors and that an outer vertex adjacent to the frontier has three.
The last condition excludes a simple cycle of length four or eight. -/
structure LocalModel (triangle : Bool) (value : Nat → Bool) : Prop where
  front : ∀ x ∈ frontier triangle, ∀ omitted,
    ∃ y ∈ candidates x [omitted], value (edgeId x y) = true
  outer : ∀ x ∈ slots, x ∉ frontier triangle → ∀ f ∈ frontier triangle,
    value (edgeId x f) = true → ∀ omitted,
    ∃ y ∈ candidates x [f,omitted], value (edgeId x y) = true
  missing : ∀ vs : List Nat, (vs.length = 4 ∨ vs.length = 8) → vs.Nodup →
    (∀ x ∈ vs, x < 10) → ∃ pair ∈ ringEdges vs, edgeAt triangle value pair = false

theorem rule_sound {triangle : Bool} {value : Nat → Bool} (model : LocalModel triangle value)
    (rule : Rule) (valid : rule.valid triangle = true) : Satisfied value rule.clause := by
  cases rule with
  | front x omitted =>
    obtain ⟨y, hy, actual⟩ := model.front x (of_decide_eq_true valid) omitted
    exact ⟨positive x y, List.mem_map.mpr ⟨y, hy, rfl⟩, actual⟩
  | outer x f omitted =>
    obtain ⟨hx, outside, hf⟩ := of_decide_eq_true valid
    cases live : value (edgeId x f) with
    | false => exact ⟨negative (x,f), List.mem_cons_self, live⟩
    | true =>
      obtain ⟨y, hy, actual⟩ := model.outer x hx outside f hf live omitted
      exact ⟨positive x y,
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y,hy,rfl⟩), actual⟩
  | ring vs =>
    obtain ⟨pre, possible⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨prop, bounded⟩ := Bool.and_eq_true_iff.mp pre
    obtain ⟨length, distinct⟩ := of_decide_eq_true prop
    obtain ⟨p, hp, missing⟩ := model.missing vs length distinct
      (fun x hx => of_decide_eq_true ((List.all_eq_true.mp bounded) x hx))
    have allowed := (List.all_eq_true.mp possible) p hp
    cases h : internal p with
    | false =>
      have fixed : stem triangle p = true := by simpa only [h, Bool.false_or] using allowed
      simp only [edgeAt,h,Bool.false_eq_true,if_false,fixed] at missing
      cases missing
    | true =>
      refine ⟨negative p, List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,h⟩,rfl⟩,?_⟩
      change value (edgeId p.1 p.2) = false
      simpa only [edgeAt,h,if_true] using missing

end W402.BallModel
#print axioms W402.BallModel.rule_sound

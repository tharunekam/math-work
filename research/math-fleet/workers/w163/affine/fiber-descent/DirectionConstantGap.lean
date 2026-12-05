import Init

namespace W163.DirectionConstantGap

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def vertices : List Nat := [0,2,6,9,14,23,26,28,29,31]

def special (x : Nat) : Bool := x == 14 || x == 26 || x == 29

def graph (x y : Nat) : Bool := !(x == y) && special x && special y

def tri (a b c : Bool) : Bool := a ^^ (b ^^ c)

def graphTri (a b c : Nat) : Bool :=
  tri (graph a b) (graph b c) (graph a c)

def directionTri (h : Nat → Bool) (a b c : Nat) : Bool :=
  tri (h (Nat.xor a b)) (h (Nat.xor b c)) (h (Nat.xor a c))

abbrev Triple := Nat × Nat × Nat

def triples : List Triple :=
  vertices.flatMap fun a =>
    vertices.flatMap fun b =>
      vertices.flatMap fun c =>
        if a < b ∧ b < c then [(a,b,c)] else []

def lineKey (t : Triple) : Nat × Nat :=
  let (a,b,c) := t
  let u := Nat.xor a b
  let v := Nat.xor b c
  let w := Nat.xor a c
  (min u (min v w), max u (max v w))

def sign (t : Triple) : Bool :=
  let (a,b,c) := t
  graphTri a b c

/-- In binary space the min and max of the three nonzero pair differences
    determine the entire line. The graph triangles agree on equal line keys. -/
theorem same_line_consistent :
    triples.all (fun s => triples.all (fun t =>
      if lineKey s = lineKey t then sign s == sign t else true)) = true := by
  decide

def bit (x i : Nat) : Bool := (x / (2^i)) % 2 == 1

def affineGraph (x y : Nat) : Bool :=
  let u := Nat.xor x y
  if u = 7 then bit x 4
  else if u = 19 then bit x 2
  else if u = 20 then bit x 2 ^^ bit x 4
  else false

/-- The explicit graph has a direction-affine extension, not merely an
    unrestricted graph primitive. Its three masks annihilate their directions. -/
theorem affine_agrees :
    vertices.all (fun x => vertices.all (fun y =>
      graph x y == affineGraph x y)) = true := by
  decide

theorem masks_annihilate :
    bit 7 4 = false ∧ bit 19 2 = false ∧
      (bit 20 2 ^^ bit 20 4) = false := by
  decide

theorem solve_false (a b c : Bool) (h : tri a b c = false) :
    c = a ^^ b := by
  unfold tri at h
  cases a <;> cases b <;> cases c <;> simp_all

theorem solve_true (a b c : Bool) (h : tri a b c = true) :
    c = (a ^^ b) ^^ true := by
  unfold tri at h
  cases a <;> cases b <;> cases c <;> simp_all

/-- Fan triangulation of the ten-edge cycle, in which each direction occurs
    twice. The graph gives exactly one odd fan triangle. -/
theorem eight_equations_impossible (h : Nat → Bool)
    (h1 : tri (h 2) (h 11) (h 9) = false)
    (h2 : tri (h 9) (h 7) (h 14) = false)
    (h3 : tri (h 14) (h 8) (h 6) = false)
    (h4 : tri (h 6) (h 28) (h 26) = false)
    (h5 : tri (h 26) (h 7) (h 29) = true)
    (h6 : tri (h 29) (h 2) (h 31) = false)
    (h7 : tri (h 31) (h 8) (h 23) = false)
    (h8 : tri (h 23) (h 11) (h 28) = false) : False := by
  have e1 := solve_false _ _ _ h1
  have e2 := solve_false _ _ _ h2
  have e3 := solve_false _ _ _ h3
  have e4 := solve_false _ _ _ h4
  have e5 := solve_true _ _ _ h5
  have e6 := solve_false _ _ _ h6
  have e7 := solve_false _ _ _ h7
  have e8 := solve_false _ _ _ h8
  rw [e7,e6,e5,e4,e3,e2,e1] at e8
  generalize h 2 = a at e8
  generalize h 11 = b at e8
  generalize h 7 = c at e8
  generalize h 8 = d at e8
  generalize h 28 = e at e8
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all

theorem no_direction_constant (h : Nat → Bool)
    (hm : ∀ a b c, a ∈ vertices → b ∈ vertices → c ∈ vertices →
      a ≠ b → a ≠ c → b ≠ c →
      directionTri h a b c = graphTri a b c) : False := by
  exact eight_equations_impossible h
    (hm 0 2 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hm 0 9 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hm 0 14 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hm 0 6 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hm 0 26 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hm 0 29 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hm 0 31 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hm 0 23 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

#print axioms same_line_consistent
#print axioms affine_agrees
#print axioms masks_annihilate
#print axioms solve_false
#print axioms solve_true
#print axioms eight_equations_impossible
#print axioms no_direction_constant

end W163.DirectionConstantGap

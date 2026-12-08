import Std

namespace Erdos132.ElevenDiameter

def endpoints : List (Nat × Nat) :=
  (List.range 11).flatMap fun a => ((List.range 11).filter (fun b => decide (a < b))).map (a, ·)

def edge (i : Nat) : Nat × Nat := endpoints[i]?.getD (0,0)

def meet (i j : Nat) : Bool :=
  let (a,b) := edge i
  let (x,y) := edge j
  decide (a=x ∨ a=y ∨ b=x ∨ b=y ∨ (a<x ∧ x<b ∧ b<y) ∨ (x<a ∧ a<y ∧ y<b))

def vertices (mask : Nat) : List Nat := (List.range 11).filter (mask.testBit ·)

def internal (mask : Nat) : List Nat :=
  (List.range 55).filter fun i => mask.testBit (edge i).1 && mask.testBit (edge i).2

def possible (chosen : List Nat) (mask : Nat) : List Nat :=
  (internal mask).filter fun i => chosen.all (fun j => meet j i)

def expected : List Nat :=
  (List.range 55).filter fun i => let delta := (edge i).2 - (edge i).1
                                  decide (delta=5 ∨ delta=6)

structure Conditions (uses : Nat → Prop) : Prop where
  crossing : ∀ i j, uses i → uses j → meet i j=true
  hitting : ∀ mask, mask<2048 → (vertices mask).length=6 → ∃e∈internal mask, uses e

def Implies (uses : Nat → Prop) (chosen : List Nat) : Prop :=
  (∀e∈chosen, uses e) → ∀e∈expected, uses e

theorem split {uses : Nat → Prop} (g : Conditions uses) {chosen : List Nat} (mask : Nat)
    (small : mask<2048) (six : (vertices mask).length=6)
    (children : ∀ e ∈ possible chosen mask, Implies uses (e::chosen)) : Implies uses chosen := by
  intro prior
  obtain ⟨e,inside,used⟩ := g.hitting mask small six
  have allowed : e ∈ possible chosen mask := List.mem_filter.mpr
    ⟨inside,List.all_eq_true.mpr fun j hj => g.crossing j e (prior j hj) used⟩
  apply children e allowed
  intro j hj
  rcases List.mem_cons.mp hj with eq | old
  · simpa [eq] using used
  · exact prior j old

theorem terminal {uses : Nat → Prop} {chosen : List Nat}
    (inc : expected.all (fun e => decide (e∈chosen))=true) : Implies uses chosen := by
  intro prior e he
  exact prior e (of_decide_eq_true (List.all_eq_true.mp inc e he))

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem node0 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [0] := by
  apply split g 252 (by decide) (by decide)
  intro e he
  have h : possible [0] 252 = [] := by decide
  rw [h] at he
  simp at he

private theorem node1 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [1] := by
  apply split g 504 (by decide) (by decide)
  intro e he
  have h : possible [1] 504 = [] := by decide
  rw [h] at he
  simp at he

private theorem node2 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [2] := by
  apply split g 1008 (by decide) (by decide)
  intro e he
  have h : possible [2] 1008 = [] := by decide
  rw [h] at he
  simp at he

private theorem node3 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [3] := by
  apply split g 2016 (by decide) (by decide)
  intro e he
  have h : possible [3] 2016 = [] := by decide
  rw [h] at he
  simp at he

private theorem node4 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [3,38,32,31,24,23,15,14,5,4] := by
  apply split g 2016 (by decide) (by decide)
  intro e he
  have h : possible [3,38,32,31,24,23,15,14,5,4] 2016 = [] := by decide
  rw [h] at he
  simp at he

private theorem node5 {uses : Nat → Prop} (_g : Conditions uses) : Implies uses [44,39,38,32,31,24,23,15,14,5,4] := by
  exact terminal (by decide)

private theorem node6 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [39,38,32,31,24,23,15,14,5,4] := by
  apply split g 2016 (by decide) (by decide)
  intro e he
  have h : possible [39,38,32,31,24,23,15,14,5,4] 2016 = [44] := by decide
  rw [h] at he
  have choices : e = 44 := by simpa using he
  subst e
  exact node5 g

private theorem node7 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [38,32,31,24,23,15,14,5,4] := by
  apply split g 1055 (by decide) (by decide)
  intro e he
  have h : possible [38,32,31,24,23,15,14,5,4] 1055 = [3,39] := by decide
  rw [h] at he
  have choices : e = 3 ∨ e = 39 := by simpa using he
  rcases choices with rfl | rfl
  · exact node4 g
  · exact node6 g

private theorem node8 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [43,32,31,24,23,15,14,5,4] := by
  apply split g 1055 (by decide) (by decide)
  intro e he
  have h : possible [43,32,31,24,23,15,14,5,4] 1055 = [] := by decide
  rw [h] at he
  simp at he

private theorem node9 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [32,31,24,23,15,14,5,4] := by
  apply split g 1008 (by decide) (by decide)
  intro e he
  have h : possible [32,31,24,23,15,14,5,4] 1008 = [38,43] := by decide
  rw [h] at he
  have choices : e = 38 ∨ e = 43 := by simpa using he
  rcases choices with rfl | rfl
  · exact node7 g
  · exact node8 g

private theorem node10 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [3,32,38,31,24,23,15,14,5,4] := by
  apply split g 2016 (by decide) (by decide)
  intro e he
  have h : possible [3,32,38,31,24,23,15,14,5,4] 2016 = [] := by decide
  rw [h] at he
  simp at he

private theorem node11 {uses : Nat → Prop} (_g : Conditions uses) : Implies uses [44,39,32,38,31,24,23,15,14,5,4] := by
  exact terminal (by decide)

private theorem node12 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [39,32,38,31,24,23,15,14,5,4] := by
  apply split g 2016 (by decide) (by decide)
  intro e he
  have h : possible [39,32,38,31,24,23,15,14,5,4] 2016 = [44] := by decide
  rw [h] at he
  have choices : e = 44 := by simpa using he
  subst e
  exact node11 g

private theorem node13 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [32,38,31,24,23,15,14,5,4] := by
  apply split g 1055 (by decide) (by decide)
  intro e he
  have h : possible [32,38,31,24,23,15,14,5,4] 1055 = [3,39] := by decide
  rw [h] at he
  have choices : e = 3 ∨ e = 39 := by simpa using he
  rcases choices with rfl | rfl
  · exact node10 g
  · exact node12 g

private theorem node14 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [38,31,24,23,15,14,5,4] := by
  apply split g 1551 (by decide) (by decide)
  intro e he
  have h : possible [38,31,24,23,15,14,5,4] 1551 = [32] := by decide
  rw [h] at he
  have choices : e = 32 := by simpa using he
  subst e
  exact node13 g

private theorem node15 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [43,31,24,23,15,14,5,4] := by
  apply split g 1055 (by decide) (by decide)
  intro e he
  have h : possible [43,31,24,23,15,14,5,4] 1055 = [] := by decide
  rw [h] at he
  simp at he

private theorem node16 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [31,24,23,15,14,5,4] := by
  apply split g 574 (by decide) (by decide)
  intro e he
  have h : possible [31,24,23,15,14,5,4] 574 = [32,38,43] := by decide
  rw [h] at he
  have choices : e = 32 ∨ e = 38 ∨ e = 43 := by simpa using he
  rcases choices with rfl | rfl | rfl
  · exact node9 g
  · exact node14 g
  · exact node15 g

private theorem node17 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [37,24,23,15,14,5,4] := by
  apply split g 1551 (by decide) (by decide)
  intro e he
  have h : possible [37,24,23,15,14,5,4] 1551 = [] := by decide
  rw [h] at he
  simp at he

private theorem node18 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [42,24,23,15,14,5,4] := by
  apply split g 543 (by decide) (by decide)
  intro e he
  have h : possible [42,24,23,15,14,5,4] 543 = [] := by decide
  rw [h] at he
  simp at he

private theorem node19 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [24,23,15,14,5,4] := by
  apply split g 504 (by decide) (by decide)
  intro e he
  have h : possible [24,23,15,14,5,4] 504 = [31,37,42] := by decide
  rw [h] at he
  have choices : e = 31 ∨ e = 37 ∨ e = 42 := by simpa using he
  rcases choices with rfl | rfl | rfl
  · exact node16 g
  · exact node17 g
  · exact node18 g

private theorem node20 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [3,38,32,24,31,23,15,14,5,4] := by
  apply split g 2016 (by decide) (by decide)
  intro e he
  have h : possible [3,38,32,24,31,23,15,14,5,4] 2016 = [] := by decide
  rw [h] at he
  simp at he

private theorem node21 {uses : Nat → Prop} (_g : Conditions uses) : Implies uses [44,39,38,32,24,31,23,15,14,5,4] := by
  exact terminal (by decide)

private theorem node22 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [39,38,32,24,31,23,15,14,5,4] := by
  apply split g 2016 (by decide) (by decide)
  intro e he
  have h : possible [39,38,32,24,31,23,15,14,5,4] 2016 = [44] := by decide
  rw [h] at he
  have choices : e = 44 := by simpa using he
  subst e
  exact node21 g

private theorem node23 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [38,32,24,31,23,15,14,5,4] := by
  apply split g 1055 (by decide) (by decide)
  intro e he
  have h : possible [38,32,24,31,23,15,14,5,4] 1055 = [3,39] := by decide
  rw [h] at he
  have choices : e = 3 ∨ e = 39 := by simpa using he
  rcases choices with rfl | rfl
  · exact node20 g
  · exact node22 g

private theorem node24 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [43,32,24,31,23,15,14,5,4] := by
  apply split g 1055 (by decide) (by decide)
  intro e he
  have h : possible [43,32,24,31,23,15,14,5,4] 1055 = [] := by decide
  rw [h] at he
  simp at he

private theorem node25 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [32,24,31,23,15,14,5,4] := by
  apply split g 1008 (by decide) (by decide)
  intro e he
  have h : possible [32,24,31,23,15,14,5,4] 1008 = [38,43] := by decide
  rw [h] at he
  have choices : e = 38 ∨ e = 43 := by simpa using he
  rcases choices with rfl | rfl
  · exact node23 g
  · exact node24 g

private theorem node26 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [3,32,38,24,31,23,15,14,5,4] := by
  apply split g 2016 (by decide) (by decide)
  intro e he
  have h : possible [3,32,38,24,31,23,15,14,5,4] 2016 = [] := by decide
  rw [h] at he
  simp at he

private theorem node27 {uses : Nat → Prop} (_g : Conditions uses) : Implies uses [44,39,32,38,24,31,23,15,14,5,4] := by
  exact terminal (by decide)

private theorem node28 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [39,32,38,24,31,23,15,14,5,4] := by
  apply split g 2016 (by decide) (by decide)
  intro e he
  have h : possible [39,32,38,24,31,23,15,14,5,4] 2016 = [44] := by decide
  rw [h] at he
  have choices : e = 44 := by simpa using he
  subst e
  exact node27 g

private theorem node29 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [32,38,24,31,23,15,14,5,4] := by
  apply split g 1055 (by decide) (by decide)
  intro e he
  have h : possible [32,38,24,31,23,15,14,5,4] 1055 = [3,39] := by decide
  rw [h] at he
  have choices : e = 3 ∨ e = 39 := by simpa using he
  rcases choices with rfl | rfl
  · exact node26 g
  · exact node28 g

private theorem node30 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [38,24,31,23,15,14,5,4] := by
  apply split g 1551 (by decide) (by decide)
  intro e he
  have h : possible [38,24,31,23,15,14,5,4] 1551 = [32] := by decide
  rw [h] at he
  have choices : e = 32 := by simpa using he
  subst e
  exact node29 g

private theorem node31 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [43,24,31,23,15,14,5,4] := by
  apply split g 1055 (by decide) (by decide)
  intro e he
  have h : possible [43,24,31,23,15,14,5,4] 1055 = [] := by decide
  rw [h] at he
  simp at he

private theorem node32 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [24,31,23,15,14,5,4] := by
  apply split g 574 (by decide) (by decide)
  intro e he
  have h : possible [24,31,23,15,14,5,4] 574 = [32,38,43] := by decide
  rw [h] at he
  have choices : e = 32 ∨ e = 38 ∨ e = 43 := by simpa using he
  rcases choices with rfl | rfl | rfl
  · exact node25 g
  · exact node30 g
  · exact node31 g

private theorem node33 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [31,23,15,14,5,4] := by
  apply split g 1799 (by decide) (by decide)
  intro e he
  have h : possible [31,23,15,14,5,4] 1799 = [24] := by decide
  rw [h] at he
  have choices : e = 24 := by simpa using he
  subst e
  exact node32 g

private theorem node34 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [37,23,15,14,5,4] := by
  apply split g 1551 (by decide) (by decide)
  intro e he
  have h : possible [37,23,15,14,5,4] 1551 = [] := by decide
  rw [h] at he
  simp at he

private theorem node35 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [42,23,15,14,5,4] := by
  apply split g 543 (by decide) (by decide)
  intro e he
  have h : possible [42,23,15,14,5,4] 543 = [] := by decide
  rw [h] at he
  simp at he

private theorem node36 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [23,15,14,5,4] := by
  apply split g 318 (by decide) (by decide)
  intro e he
  have h : possible [23,15,14,5,4] 318 = [24,31,37,42] := by decide
  rw [h] at he
  have choices : e = 24 ∨ e = 31 ∨ e = 37 ∨ e = 42 := by simpa using he
  rcases choices with rfl | rfl | rfl | rfl
  · exact node19 g
  · exact node33 g
  · exact node34 g
  · exact node35 g

private theorem node37 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [30,15,14,5,4] := by
  apply split g 1799 (by decide) (by decide)
  intro e he
  have h : possible [30,15,14,5,4] 1799 = [] := by decide
  rw [h] at he
  simp at he

private theorem node38 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [36,15,14,5,4] := by
  apply split g 783 (by decide) (by decide)
  intro e he
  have h : possible [36,15,14,5,4] 783 = [] := by decide
  rw [h] at he
  simp at he

private theorem node39 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [41,15,14,5,4] := by
  apply split g 287 (by decide) (by decide)
  intro e he
  have h : possible [41,15,14,5,4] 287 = [] := by decide
  rw [h] at he
  simp at he

private theorem node40 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [15,14,5,4] := by
  apply split g 252 (by decide) (by decide)
  intro e he
  have h : possible [15,14,5,4] 252 = [23,30,36,41] := by decide
  rw [h] at he
  have choices : e = 23 ∨ e = 30 ∨ e = 36 ∨ e = 41 := by simpa using he
  rcases choices with rfl | rfl | rfl | rfl
  · exact node36 g
  · exact node37 g
  · exact node38 g
  · exact node39 g

private theorem node41 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [3,38,32,31,24,15,23,14,5,4] := by
  apply split g 2016 (by decide) (by decide)
  intro e he
  have h : possible [3,38,32,31,24,15,23,14,5,4] 2016 = [] := by decide
  rw [h] at he
  simp at he

private theorem node42 {uses : Nat → Prop} (_g : Conditions uses) : Implies uses [44,39,38,32,31,24,15,23,14,5,4] := by
  exact terminal (by decide)

private theorem node43 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [39,38,32,31,24,15,23,14,5,4] := by
  apply split g 2016 (by decide) (by decide)
  intro e he
  have h : possible [39,38,32,31,24,15,23,14,5,4] 2016 = [44] := by decide
  rw [h] at he
  have choices : e = 44 := by simpa using he
  subst e
  exact node42 g

private theorem node44 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [38,32,31,24,15,23,14,5,4] := by
  apply split g 1055 (by decide) (by decide)
  intro e he
  have h : possible [38,32,31,24,15,23,14,5,4] 1055 = [3,39] := by decide
  rw [h] at he
  have choices : e = 3 ∨ e = 39 := by simpa using he
  rcases choices with rfl | rfl
  · exact node41 g
  · exact node43 g

private theorem node45 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [43,32,31,24,15,23,14,5,4] := by
  apply split g 1055 (by decide) (by decide)
  intro e he
  have h : possible [43,32,31,24,15,23,14,5,4] 1055 = [] := by decide
  rw [h] at he
  simp at he

private theorem node46 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [32,31,24,15,23,14,5,4] := by
  apply split g 1008 (by decide) (by decide)
  intro e he
  have h : possible [32,31,24,15,23,14,5,4] 1008 = [38,43] := by decide
  rw [h] at he
  have choices : e = 38 ∨ e = 43 := by simpa using he
  rcases choices with rfl | rfl
  · exact node44 g
  · exact node45 g

private theorem node47 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [3,32,38,31,24,15,23,14,5,4] := by
  apply split g 2016 (by decide) (by decide)
  intro e he
  have h : possible [3,32,38,31,24,15,23,14,5,4] 2016 = [] := by decide
  rw [h] at he
  simp at he

private theorem node48 {uses : Nat → Prop} (_g : Conditions uses) : Implies uses [44,39,32,38,31,24,15,23,14,5,4] := by
  exact terminal (by decide)

private theorem node49 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [39,32,38,31,24,15,23,14,5,4] := by
  apply split g 2016 (by decide) (by decide)
  intro e he
  have h : possible [39,32,38,31,24,15,23,14,5,4] 2016 = [44] := by decide
  rw [h] at he
  have choices : e = 44 := by simpa using he
  subst e
  exact node48 g

private theorem node50 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [32,38,31,24,15,23,14,5,4] := by
  apply split g 1055 (by decide) (by decide)
  intro e he
  have h : possible [32,38,31,24,15,23,14,5,4] 1055 = [3,39] := by decide
  rw [h] at he
  have choices : e = 3 ∨ e = 39 := by simpa using he
  rcases choices with rfl | rfl
  · exact node47 g
  · exact node49 g

private theorem node51 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [38,31,24,15,23,14,5,4] := by
  apply split g 1551 (by decide) (by decide)
  intro e he
  have h : possible [38,31,24,15,23,14,5,4] 1551 = [32] := by decide
  rw [h] at he
  have choices : e = 32 := by simpa using he
  subst e
  exact node50 g

private theorem node52 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [43,31,24,15,23,14,5,4] := by
  apply split g 1055 (by decide) (by decide)
  intro e he
  have h : possible [43,31,24,15,23,14,5,4] 1055 = [] := by decide
  rw [h] at he
  simp at he

private theorem node53 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [31,24,15,23,14,5,4] := by
  apply split g 574 (by decide) (by decide)
  intro e he
  have h : possible [31,24,15,23,14,5,4] 574 = [32,38,43] := by decide
  rw [h] at he
  have choices : e = 32 ∨ e = 38 ∨ e = 43 := by simpa using he
  rcases choices with rfl | rfl | rfl
  · exact node46 g
  · exact node51 g
  · exact node52 g

private theorem node54 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [37,24,15,23,14,5,4] := by
  apply split g 1551 (by decide) (by decide)
  intro e he
  have h : possible [37,24,15,23,14,5,4] 1551 = [] := by decide
  rw [h] at he
  simp at he

private theorem node55 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [42,24,15,23,14,5,4] := by
  apply split g 543 (by decide) (by decide)
  intro e he
  have h : possible [42,24,15,23,14,5,4] 543 = [] := by decide
  rw [h] at he
  simp at he

private theorem node56 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [24,15,23,14,5,4] := by
  apply split g 504 (by decide) (by decide)
  intro e he
  have h : possible [24,15,23,14,5,4] 504 = [31,37,42] := by decide
  rw [h] at he
  have choices : e = 31 ∨ e = 37 ∨ e = 42 := by simpa using he
  rcases choices with rfl | rfl | rfl
  · exact node53 g
  · exact node54 g
  · exact node55 g

private theorem node57 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [3,38,32,24,31,15,23,14,5,4] := by
  apply split g 2016 (by decide) (by decide)
  intro e he
  have h : possible [3,38,32,24,31,15,23,14,5,4] 2016 = [] := by decide
  rw [h] at he
  simp at he

private theorem node58 {uses : Nat → Prop} (_g : Conditions uses) : Implies uses [44,39,38,32,24,31,15,23,14,5,4] := by
  exact terminal (by decide)

private theorem node59 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [39,38,32,24,31,15,23,14,5,4] := by
  apply split g 2016 (by decide) (by decide)
  intro e he
  have h : possible [39,38,32,24,31,15,23,14,5,4] 2016 = [44] := by decide
  rw [h] at he
  have choices : e = 44 := by simpa using he
  subst e
  exact node58 g

private theorem node60 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [38,32,24,31,15,23,14,5,4] := by
  apply split g 1055 (by decide) (by decide)
  intro e he
  have h : possible [38,32,24,31,15,23,14,5,4] 1055 = [3,39] := by decide
  rw [h] at he
  have choices : e = 3 ∨ e = 39 := by simpa using he
  rcases choices with rfl | rfl
  · exact node57 g
  · exact node59 g

private theorem node61 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [43,32,24,31,15,23,14,5,4] := by
  apply split g 1055 (by decide) (by decide)
  intro e he
  have h : possible [43,32,24,31,15,23,14,5,4] 1055 = [] := by decide
  rw [h] at he
  simp at he

private theorem node62 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [32,24,31,15,23,14,5,4] := by
  apply split g 1008 (by decide) (by decide)
  intro e he
  have h : possible [32,24,31,15,23,14,5,4] 1008 = [38,43] := by decide
  rw [h] at he
  have choices : e = 38 ∨ e = 43 := by simpa using he
  rcases choices with rfl | rfl
  · exact node60 g
  · exact node61 g

private theorem node63 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [3,32,38,24,31,15,23,14,5,4] := by
  apply split g 2016 (by decide) (by decide)
  intro e he
  have h : possible [3,32,38,24,31,15,23,14,5,4] 2016 = [] := by decide
  rw [h] at he
  simp at he

private theorem node64 {uses : Nat → Prop} (_g : Conditions uses) : Implies uses [44,39,32,38,24,31,15,23,14,5,4] := by
  exact terminal (by decide)

private theorem node65 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [39,32,38,24,31,15,23,14,5,4] := by
  apply split g 2016 (by decide) (by decide)
  intro e he
  have h : possible [39,32,38,24,31,15,23,14,5,4] 2016 = [44] := by decide
  rw [h] at he
  have choices : e = 44 := by simpa using he
  subst e
  exact node64 g

private theorem node66 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [32,38,24,31,15,23,14,5,4] := by
  apply split g 1055 (by decide) (by decide)
  intro e he
  have h : possible [32,38,24,31,15,23,14,5,4] 1055 = [3,39] := by decide
  rw [h] at he
  have choices : e = 3 ∨ e = 39 := by simpa using he
  rcases choices with rfl | rfl
  · exact node63 g
  · exact node65 g

private theorem node67 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [38,24,31,15,23,14,5,4] := by
  apply split g 1551 (by decide) (by decide)
  intro e he
  have h : possible [38,24,31,15,23,14,5,4] 1551 = [32] := by decide
  rw [h] at he
  have choices : e = 32 := by simpa using he
  subst e
  exact node66 g

private theorem node68 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [43,24,31,15,23,14,5,4] := by
  apply split g 1055 (by decide) (by decide)
  intro e he
  have h : possible [43,24,31,15,23,14,5,4] 1055 = [] := by decide
  rw [h] at he
  simp at he

private theorem node69 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [24,31,15,23,14,5,4] := by
  apply split g 574 (by decide) (by decide)
  intro e he
  have h : possible [24,31,15,23,14,5,4] 574 = [32,38,43] := by decide
  rw [h] at he
  have choices : e = 32 ∨ e = 38 ∨ e = 43 := by simpa using he
  rcases choices with rfl | rfl | rfl
  · exact node62 g
  · exact node67 g
  · exact node68 g

private theorem node70 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [31,15,23,14,5,4] := by
  apply split g 1799 (by decide) (by decide)
  intro e he
  have h : possible [31,15,23,14,5,4] 1799 = [24] := by decide
  rw [h] at he
  have choices : e = 24 := by simpa using he
  subst e
  exact node69 g

private theorem node71 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [37,15,23,14,5,4] := by
  apply split g 1551 (by decide) (by decide)
  intro e he
  have h : possible [37,15,23,14,5,4] 1551 = [] := by decide
  rw [h] at he
  simp at he

private theorem node72 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [42,15,23,14,5,4] := by
  apply split g 543 (by decide) (by decide)
  intro e he
  have h : possible [42,15,23,14,5,4] 543 = [] := by decide
  rw [h] at he
  simp at he

private theorem node73 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [15,23,14,5,4] := by
  apply split g 318 (by decide) (by decide)
  intro e he
  have h : possible [15,23,14,5,4] 318 = [24,31,37,42] := by decide
  rw [h] at he
  have choices : e = 24 ∨ e = 31 ∨ e = 37 ∨ e = 42 := by simpa using he
  rcases choices with rfl | rfl | rfl | rfl
  · exact node56 g
  · exact node70 g
  · exact node71 g
  · exact node72 g

private theorem node74 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [23,14,5,4] := by
  apply split g 1923 (by decide) (by decide)
  intro e he
  have h : possible [23,14,5,4] 1923 = [15] := by decide
  rw [h] at he
  have choices : e = 15 := by simpa using he
  subst e
  exact node73 g

private theorem node75 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [30,14,5,4] := by
  apply split g 1799 (by decide) (by decide)
  intro e he
  have h : possible [30,14,5,4] 1799 = [] := by decide
  rw [h] at he
  simp at he

private theorem node76 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [36,14,5,4] := by
  apply split g 783 (by decide) (by decide)
  intro e he
  have h : possible [36,14,5,4] 783 = [] := by decide
  rw [h] at he
  simp at he

private theorem node77 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [41,14,5,4] := by
  apply split g 287 (by decide) (by decide)
  intro e he
  have h : possible [41,14,5,4] 287 = [] := by decide
  rw [h] at he
  simp at he

private theorem node78 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [14,5,4] := by
  apply split g 190 (by decide) (by decide)
  intro e he
  have h : possible [14,5,4] 190 = [15,23,30,36,41] := by decide
  rw [h] at he
  have choices : e = 15 ∨ e = 23 ∨ e = 30 ∨ e = 36 ∨ e = 41 := by simpa using he
  rcases choices with rfl | rfl | rfl | rfl | rfl
  · exact node40 g
  · exact node74 g
  · exact node75 g
  · exact node76 g
  · exact node77 g

private theorem node79 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [22,5,4] := by
  apply split g 1923 (by decide) (by decide)
  intro e he
  have h : possible [22,5,4] 1923 = [] := by decide
  rw [h] at he
  simp at he

private theorem node80 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [29,5,4] := by
  apply split g 903 (by decide) (by decide)
  intro e he
  have h : possible [29,5,4] 903 = [] := by decide
  rw [h] at he
  simp at he

private theorem node81 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [35,5,4] := by
  apply split g 399 (by decide) (by decide)
  intro e he
  have h : possible [35,5,4] 399 = [] := by decide
  rw [h] at he
  simp at he

private theorem node82 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [40,5,4] := by
  apply split g 159 (by decide) (by decide)
  intro e he
  have h : possible [40,5,4] 159 = [] := by decide
  rw [h] at he
  simp at he

private theorem node83 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [5,4] := by
  apply split g 126 (by decide) (by decide)
  intro e he
  have h : possible [5,4] 126 = [14,22,29,35,40] := by decide
  rw [h] at he
  have choices : e = 14 ∨ e = 22 ∨ e = 29 ∨ e = 35 ∨ e = 40 := by simpa using he
  rcases choices with rfl | rfl | rfl | rfl | rfl
  · exact node78 g
  · exact node79 g
  · exact node80 g
  · exact node81 g
  · exact node82 g

private theorem node84 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [6,4] := by
  apply split g 126 (by decide) (by decide)
  intro e he
  have h : possible [6,4] 126 = [] := by decide
  rw [h] at he
  simp at he

private theorem node85 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [7,4] := by
  apply split g 126 (by decide) (by decide)
  intro e he
  have h : possible [7,4] 126 = [] := by decide
  rw [h] at he
  simp at he

private theorem node86 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [8,4] := by
  apply split g 126 (by decide) (by decide)
  intro e he
  have h : possible [8,4] 126 = [] := by decide
  rw [h] at he
  simp at he

private theorem node87 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [9,4] := by
  apply split g 126 (by decide) (by decide)
  intro e he
  have h : possible [9,4] 126 = [] := by decide
  rw [h] at he
  simp at he

private theorem node88 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [4] := by
  apply split g 1985 (by decide) (by decide)
  intro e he
  have h : possible [4] 1985 = [5,6,7,8,9] := by decide
  rw [h] at he
  have choices : e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 := by simpa using he
  rcases choices with rfl | rfl | rfl | rfl | rfl
  · exact node83 g
  · exact node84 g
  · exact node85 g
  · exact node86 g
  · exact node87 g

private theorem node89 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [10] := by
  apply split g 249 (by decide) (by decide)
  intro e he
  have h : possible [10] 249 = [] := by decide
  rw [h] at he
  simp at he

private theorem node90 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [11] := by
  apply split g 497 (by decide) (by decide)
  intro e he
  have h : possible [11] 497 = [] := by decide
  rw [h] at he
  simp at he

private theorem node91 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [12] := by
  apply split g 993 (by decide) (by decide)
  intro e he
  have h : possible [12] 993 = [] := by decide
  rw [h] at he
  simp at he

private theorem node92 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [13] := by
  apply split g 1985 (by decide) (by decide)
  intro e he
  have h : possible [13] 1985 = [] := by decide
  rw [h] at he
  simp at he

private theorem node93 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [19] := by
  apply split g 243 (by decide) (by decide)
  intro e he
  have h : possible [19] 243 = [] := by decide
  rw [h] at he
  simp at he

private theorem node94 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [20] := by
  apply split g 483 (by decide) (by decide)
  intro e he
  have h : possible [20] 483 = [] := by decide
  rw [h] at he
  simp at he

private theorem node95 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [21] := by
  apply split g 963 (by decide) (by decide)
  intro e he
  have h : possible [21] 963 = [] := by decide
  rw [h] at he
  simp at he

private theorem node96 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [27] := by
  apply split g 231 (by decide) (by decide)
  intro e he
  have h : possible [27] 231 = [] := by decide
  rw [h] at he
  simp at he

private theorem node97 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [28] := by
  apply split g 455 (by decide) (by decide)
  intro e he
  have h : possible [28] 455 = [] := by decide
  rw [h] at he
  simp at he

private theorem node98 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [34] := by
  apply split g 207 (by decide) (by decide)
  intro e he
  have h : possible [34] 207 = [] := by decide
  rw [h] at he
  simp at he

private theorem node99 {uses : Nat → Prop} (g : Conditions uses) : Implies uses [] := by
  apply split g 63 (by decide) (by decide)
  intro e he
  have h : possible [] 63 = [0,1,2,3,4,10,11,12,13,19,20,21,27,28,34] := by decide
  rw [h] at he
  have choices : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 10 ∨ e = 11 ∨ e = 12 ∨ e = 13 ∨ e = 19 ∨ e = 20 ∨ e = 21 ∨ e = 27 ∨ e = 28 ∨ e = 34 := by simpa using he
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node0 g
  · exact node1 g
  · exact node2 g
  · exact node3 g
  · exact node88 g
  · exact node89 g
  · exact node90 g
  · exact node91 g
  · exact node92 g
  · exact node93 g
  · exact node94 g
  · exact node95 g
  · exact node96 g
  · exact node97 g
  · exact node98 g

theorem forced {uses : Nat → Prop} (g : Conditions uses) : ∀ e ∈ expected, uses e :=
  node99 g (by simp)

theorem characterized {uses : Nat → Prop} (g : Conditions uses) {e : Nat} (small : e<55) :
    uses e ↔ e∈expected := by
  constructor
  · intro he
    by_cases hn : e∈expected
    · exact hn
    exfalso
    have allCross : expected.all (fun j => meet e j)=true :=
      List.all_eq_true.mpr fun j hj => g.crossing e j he (forced g j hj)
    have valid : (List.range 55).all (fun k => decide (k∈expected) || !(expected.all (fun j => meet k j)))=true := by decide
    have tested := List.all_eq_true.mp valid e (List.mem_range.mpr small)
    simp [hn,allCross] at tested
  · exact forced g e

end Erdos132.ElevenDiameter
#print axioms Erdos132.ElevenDiameter.characterized

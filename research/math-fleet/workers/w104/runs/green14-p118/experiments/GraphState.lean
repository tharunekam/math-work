import PinGraph
import PackedRowPairs

namespace Green14Packed.Sweep.RowExclusions

structure GraphState where
  blue : Nat
  graph : Nat → Nat

def GraphState.Valid (s : GraphState) (c : Nat → Bool) : Prop :=
  (∀ p, s.blue.testBit p = true → c p = false) ∧
    (∀ p q, (s.graph p).testBit q = true → Incompatible c p q)

def fromPins (pins : List (Fin 218 × Bool)) : GraphState :=
  ⟨blueFromPins pins,graphFromPins pins⟩

theorem fromPins_valid {c : Nat → Bool} (nr : NoRedTriples c)
    (pins : List (Fin 218 × Bool)) (fixed : Iteration.agrees c pins) :
    (fromPins pins).Valid c := ⟨blueFromPins_sound pins fixed,graphFromPins_sound nr pins fixed⟩

/-- Fixing a red point makes every current neighbor blue and creates an edge for
each remaining pair that would complete a red progression with that point. -/
def chooseRed (s : GraphState) (p : Nat) : GraphState :=
  ⟨s.blue ||| s.graph p,fixRed s.graph p⟩

theorem chooseRed_valid {c : Nat → Bool} (nr : NoRedTriples c) {s : GraphState}
    (good : s.Valid c) {p : Nat} (red : c p = true) : (chooseRed s p).Valid c := by
  refine ⟨?_,fixRed_sound nr good.2 red⟩
  intro q h
  change (s.blue ||| s.graph p).testBit q = true at h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with old | edge
  · exact good.1 q old
  · cases hq : c q with
    | false => rfl
    | true => exact False.elim (good.2 p q edge red hq)

def chooseBlue (s : GraphState) (p : Nat) : GraphState :=
  ⟨s.blue ||| (1 <<< p),s.graph⟩

theorem chooseBlue_valid {c : Nat → Bool} {s : GraphState}
    (good : s.Valid c) {p : Nat} (blue : c p = false) : (chooseBlue s p).Valid c := by
  refine ⟨?_,good.2⟩
  intro q h
  change (s.blue ||| (1 <<< p)).testBit q = true at h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with old | new
  · exact good.1 q old
  · have same : p=q := by simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm] using new
    simpa [←same] using blue

def progression (a d : Nat) := List.ofFn (fun j : Fin 15 => a+j.val*d)

def learnRow (s : GraphState) (a d : Nat) : GraphState :=
  ⟨s.blue,updateGraph s.blue ((1 <<< 218)-1) s.graph geometricThirds (progression a d)⟩

theorem learnRow_valid {c : Nat → Bool} (nr : NoRedTriples c) (nb : NoBlueRuns c)
    {s : GraphState} (good : s.Valid c) (a d : Nat) (positive : 0<d) (bound : a+14*d<218) :
    (learnRow s a d).Valid c :=
  ⟨good.1,updateGraph_sound good.1 good.2 (geometricThirds_sound nr)
    (progression_row_red nb a d positive bound)⟩

/-- All potential red positions on a selected blue progression. -/
def possibleMask (blue : Nat) : List Nat → Nat
  | [] => 0
  | q::qs => if blue.testBit q then possibleMask blue qs
    else (1 <<< q) ||| possibleMask blue qs

private theorem possibleMask_hit {blue q : Nat} (xs : List Nat)
    (inside : q ∈ xs) (known : blue.testBit q ≠ true) :
    (possibleMask blue xs).testBit q = true := by
  induction xs with
  | nil => simp at inside
  | cons p tail ih =>
    by_cases fixed : blue.testBit p = true
    · simp only [possibleMask,if_pos fixed]
      rcases List.mem_cons.mp inside with e | more
      · exact False.elim (known (by simpa [e] using fixed))
      · exact ih more
    · simp only [possibleMask,if_neg fixed]
      rw [Nat.testBit_or,Bool.or_eq_true]
      rcases List.mem_cons.mp inside with e | more
      · exact Or.inl (by simp [e,Nat.shiftLeft_eq])
      · exact Or.inr (ih more)

theorem rowConflict {c : Nat → Bool} (nb : NoBlueRuns c) {s : GraphState}
    (good : s.Valid c) (a d : Nat) (positive : 0<d) (bound : a+14*d<218)
    (empty : possibleMask s.blue (progression a d) = 0) : False := by
  obtain ⟨q,mem,red⟩ := progression_row_red nb a d positive bound
  have miss : s.blue.testBit q ≠ true := fun flag => by rw [good.1 q flag] at red; contradiction
  have hit := possibleMask_hit (progression a d) mem miss
  rw [empty] at hit
  simp at hit

theorem rowSingleton {c : Nat → Bool} (nb : NoBlueRuns c) {s : GraphState}
    (good : s.Valid c) (a d p : Nat) (positive : 0<d) (bound : a+14*d<218)
    (single : possibleMask s.blue (progression a d) = 1 <<< p) : c p = true := by
  obtain ⟨q,mem,red⟩ := progression_row_red nb a d positive bound
  have miss : s.blue.testBit q ≠ true := fun flag => by rw [good.1 q flag] at red; contradiction
  have hit := possibleMask_hit (progression a d) mem miss
  rw [single] at hit
  have same : p=q := by simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm] using hit
  simpa [same] using red

#print axioms learnRow_valid
#print axioms rowConflict
#print axioms rowSingleton
end Green14Packed.Sweep.RowExclusions

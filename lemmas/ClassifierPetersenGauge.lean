import ClassifierPetersenRoutes

/-!
# Gauge normalization of the lift

Choose sheet origins using the tree of all nine edges incident to the
three neighbors of {0,1}. Only the nonzero ranks of colors 2,3,4 can
then carry a nonzero bit.
-/

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall Cage70.PetersenMates

def TreeZero (w : EdgeBits) : Prop :=
  w 0 0 = 0 ∧ w 0 1 = 0 ∧ w 0 2 = 0 ∧
  w 1 0 = 0 ∧ w 1 1 = 0 ∧ w 1 2 = 0 ∧
  w 2 0 = 0 ∧ w 3 0 = 0 ∧ w 4 0 = 0

def potential (w : EdgeBits) (P : Finset Color) : Sheet :=
  if P = {3,4} then w 2 0 else
  if P = {2,4} then w 3 0 else
  if P = {2,3} then w 4 0 else
  if P = {1,2} then w 0 0 + w 2 0 else
  if P = {1,3} then w 0 1 + w 3 0 else
  if P = {1,4} then w 0 2 + w 4 0 else
  if P = {0,2} then w 1 0 + w 2 0 else
  if P = {0,4} then w 1 1 + w 4 0 else
  if P = {0,3} then w 1 2 + w 3 0 else
  0

def normalize (w : EdgeBits) : EdgeBits :=
  fun a r => w a r + potential w (firstPair a r) + potential w (secondPair a r)

theorem normalize_tree (w : EdgeBits) : TreeZero (normalize w) := by
  have one : ∀ x y : Sheet, x + (x + y) + y = 0 := by decide
  have two : ∀ x : Sheet, x + 0 + x = 0 := by decide
  exact ⟨one (w 0 0) (w 2 0), one (w 0 1) (w 3 0), one (w 0 2) (w 4 0),
    one (w 1 0) (w 2 0), one (w 1 1) (w 4 0), one (w 1 2) (w 3 0),
    two (w 2 0), two (w 3 0), two (w 4 0)⟩

def pull (c : Chart) (P : GroupLabel) : Finset Color :=
  univ.filter (fun a => c a ∈ P)

theorem pull_map (c : Chart) (P : Finset Color) : pull c (P.map c) = P := by
  ext i
  simp [pull]

variable {R : Matrix35} {S : GroupLabel} {l : SectionMap} {v : VoltageMap}

theorem normalized_sections (c : Chart) (hl : Sections R S l) (hv : Voltages R S l v) :
    ∃ l' v', Sections R S l' ∧ Voltages R S l' v' ∧ TreeZero (chartBits c v') := by
  let t := fun P : GroupLabel => potential (chartBits c v) (pull c P)
  let l' : SectionMap := fun P i => l P (i + t P)
  let v' : VoltageMap := fun P Q => v P Q + t P + t Q
  refine ⟨l', v', ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨hinj, hrange⟩ := hl P hP
    refine ⟨fun _ _ he => add_right_cancel (hinj he), ?_⟩
    intro z
    rw [hrange]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i + t P, by simp only [l', add_twice]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i + t P, rfl⟩
  · have aux : ∀ i j x y z : Sheet, j + y = i + x + z ↔ j = i + (z + x + y) := by
      decide
    intro P Q ha i j
    exact (hv P Q ha (i + t P) (j + t Q)).trans (aux i j _ _ _)
  · have eq : chartBits c v' = normalize (chartBits c v) := by
      funext a r
      simp only [chartBits, v', t, leftLabel, rightLabel, pull_map, normalize]
    rw [eq]
    exact normalize_tree _

end Cage70.Petersen

#print axioms Cage70.Petersen.normalize_tree
#print axioms Cage70.Petersen.normalized_sections

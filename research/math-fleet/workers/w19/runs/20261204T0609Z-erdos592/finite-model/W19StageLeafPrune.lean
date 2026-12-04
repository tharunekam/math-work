/- SPDX-License-Identifier: Apache-2.0
Use arbitrary-height physical pruning in the native stage table and LeafMask
relation of the accepted Erdős 591 proof, preserving the actual completed slot.
-/
import W19PhysicalPrune
import W19PhysicalStages
import W19TwoPart6
namespace W19StageLeafPrune
open Erdos591Proof W19PhysicalStages W19ControlShape W19CursorTransfer
  W19PlainFinish W19MarkedCuts W19PhysicalLeafMask

def legacy : Event → OEvent
  | .architect n => .architect n
  | .builder n => .builder n
  | .cut => .cut

theorem inverseEvents (u : List Event) (v : List OEvent) :
    (u.map legacy).map event = u ∧ (v.map event).map legacy = v := by
  constructor
  · induction u with
    | nil => rfl
    | cons a u ih => cases a <;> exact congrArg (List.cons _) ih
  · induction v with
    | nil => rfl
    | cons a v ih => cases a <;> exact congrArg (List.cons _) ih

theorem nativeRead {A : Type} {p : Script A} {s x} (h : Reads p s x) :
    HeightTwoGame.Reads (script p) (s.map legacy) x := by
  induction h with
  | done => exact .done _
  | architect _ ih => exact .architect ih
  | builder _ ih => exact .builder ih
  | cut _ ih => exact .cut ih

theorem nativeMask {k : ℕ → Bool} {s t} (h : LeafMask k s t) :
    HeightTwoGame.LeafMask k (s.map legacy) (t.map legacy) := by
  induction h with
  | nil => exact .nil
  | dropBuilder n _ ih => exact .dropBuilder n ih
  | dropArchitect n _ ih => exact .dropArchitect n ih
  | builder n _ ih => exact .builder n ih
  | architect le _ ih => exact .architect le ih
  | leaf n _ ih =>
    cases e : k n <;> simpa [e,legacy] using HeightTwoGame.LeafMask.leaf n ih

/-- Coarsen the specific completed slot chosen by stage ancestry, without
replacing its endpoint or advancing to a different occurrence of that value. -/
theorem slot {d : ℕ} (g : ℕ → ℕ) (i : ℕ) (x : Value (d+1)) (k : ℕ → Bool)
    (done : (HeightTwoGame.stageTable g (script (root d)) i).slot i = .inl x) :
    ∃ u : List OEvent, HeightTwoGame.Reads (script (root d)) u x ∧
      HeightTwoGame.LeafMask k u (HeightTwoGame.branchTrace g (script (root d)) i) ∧
      Reads (root d) (u.map event) x := by
  let orig := HeightTwoGame.branchTrace g (script (root d)) i
  have rd : Reads (root d) (orig.map event) x :=
    W19PhysicalStages.reads _ (HeightTwoGame.finalStageReads g _ i x done).1
  obtain ⟨v,r,h⟩ := W19PhysicalPrune.rootPrune k d rd
  obtain ⟨vl,ol⟩ := inverseEvents v orig
  refine ⟨v.map legacy,nativeRead r,?_,vl.symm ▸ r⟩
  change HeightTwoGame.LeafMask k (v.map legacy) orig
  rw [← ol]
  exact nativeMask h
end W19StageLeafPrune

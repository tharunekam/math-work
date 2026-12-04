/- SPDX-License-Identifier: Apache-2.0
Every nontrivial convex partition of an earlier bandCopy fails the
last-child condition at its outer finite successor node: its ladder step
ends with a literal one-child word. This locates the needed padding change.
-/
import W19OmegaSuccessorScene
namespace W19OmegaUnaryObstruction
open Set W19OmegaRows W19OmegaTrace W19OmegaSparse W19OmegaLadder W19OmegaSplitLevels
open W19OmegaRootCuts W19OmegaBinaryScene W19OmegaBands Erdos591Proof
noncomputable section

def UnaryTop : (m : ℕ) → Nest ℕ m → Prop
  | 0,_ => False
  | m+1,w => ∃ z : Nest ℕ m, w=one z

theorem lift_unary_of_gap {n m : ℕ} (p : Lift n m) (g : ℕ → ℕ) (moves : p.Moves g)
    (gap : g n<m) (x : Nest ℕ n) : UnaryTop m (p.realize x) := by
  cases p with
  | atom => exact (Nat.not_lt_zero _ gap).elim
  | unary p => exact ⟨_,rfl⟩
  | branch p => exact (moves.2.not_lt gap).elim

theorem band_unary (f : ℕ → ℕ) (hf : StrictMono f) (n : ℕ) (x : Nest ℕ n) :
    UnaryTop (top f n) (result f hf n x) := by
  apply lift_unary_of_gap _ (move f n) (padding_moves f hf n)
  exact hf (by change start (slot n)+(n+1)<start (slot n)+n+2; omega)

/-- Physical terminal sequence under the final immediate child. -/
def finalLeaves {X : Type} (e : X → List ℕ) : (k : ℕ) → Tuple X k → List ℕ
  | 0,_ => []
  | 1,p => e (ofLex p).1
  | k+2,p => finalLeaves e (k+1) (ofLex p).2

def NoLast (A B : Set ℕ) : (m : ℕ) → Nest ℕ m → Prop
  | 0,_ => True
  | m+1,w => ∀ a∈finalLeaves (leaves m) w.len w.letters, ¬ Cut A B a

theorem unary_iff {A B : Set ℕ} {m : ℕ} {x : Nest ℕ m} (h : UnaryTop m x) :
    NoLast A B m x ↔ ∀ a∈leaves m x,¬ Cut A B a := by
  cases m with
  | zero => exact h.elim
  | succ m =>
    obtain ⟨z,rfl⟩ := h
    change (∀ a∈leaves m z, ¬ Cut A B a) ↔ ∀ a∈leaves m z ++ [], ¬ Cut A B a
    rw [List.append_nil]

/-- For every bandCopy row and every opponent with at least one actual
nonfinal owner-run end, its outer finite successor node fails clause (iii)
of Schipperus's good-partition definition. -/
theorem band_violates_last (f : ℕ → ℕ) (hf : StrictMono f) (n : ℕ) (x : Nest ℕ n)
    (B : Set ℕ) (cuts : ∃ a,Cut (support (bandCopy f hf (row n x))) B a) :
    ¬ NoLast (support (bandCopy f hf (row n x))) B (top f n) (result f hf n x) := by
  intro good
  obtain ⟨a,ha⟩ := cuts
  exact (unary_iff (band_unary f hf n x)).mp good a ha.1 ha

end
end W19OmegaUnaryObstruction

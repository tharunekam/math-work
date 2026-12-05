import Init

namespace MO515077.OppositeParity

variable {V : Type} (E : V → V → Prop) (root : V) (height : V → Nat)

/-- Words in a directed graph with their exact lengths. -/
inductive Word : V → Nat → Prop where
  | empty : Word root 0
  | extend {v w : V} {d : Nat} : Word v d → E v w → Word w (d+1)

/-- Reach a vertex from a horizontal endpoint along nonhorizontal edges,
charging one for a descending step and zero for an ascending step. -/
inductive Vertical : V → Nat → Prop where
  | start {v w : V} : E v w → height v = height w → Vertical w 0
  | ascend {v w : V} {k : Nat} : Vertical v k → E v w →
      height w = height v + 1 → Vertical w k
  | descend {v w : V} {k : Nat} : Vertical v k → E v w →
      height v = height w + 1 → Vertical w (k+1)

variable {E root height}

/-- Each vertical certificate gives an actual opposite-parity word. -/
theorem word_of_vertical
    (shortest : ∀ v, Word E root v (height v))
    {v k} (cert : Vertical E height v k) :
    Word E root v (height v + 1 + 2*k) := by
  induction cert with
  | start edge flat =>
    have w := Word.extend (shortest _) edge
    simpa only [flat, Nat.mul_zero, Nat.add_zero] using w
  | @ascend x y j _ edge rise ih =>
    have eq : height y + 1 + 2*j = height x + 1 + 2*j + 1 := by omega
    rw [eq]
    exact Word.extend ih edge
  | @descend x y j _ edge fall ih =>
    have eq : height y + 1 + 2*(j+1) = height x + 1 + 2*j + 1 := by omega
    rw [eq]
    exact Word.extend ih edge

/-- Every opposite-parity word contains sufficient descending steps after
its last horizontal edge to yield a vertical certificate of no greater cost. -/
theorem vertical_of_word
    (zero : height root = 0)
    (lower : ∀ {v d}, Word E root v d → height v ≤ d)
    (unit : ∀ {v w}, E v w → height w ≤ height v + 1 ∧ height v ≤ height w + 1)
    {v d} (word : Word E root v d) (opposite : d % 2 ≠ height v % 2) :
    ∃ k, Vertical E height v k ∧ height v + 1 + 2*k ≤ d := by
  induction word with
  | empty => simp [zero] at opposite
  | @extend u v d prev edge ih =>
    have bounds := unit edge
    have low := lower prev
    by_cases flat : height u = height v
    · refine ⟨0, Vertical.start edge flat, ?_⟩
      omega
    · have prevOdd : d % 2 ≠ height u % 2 := by omega
      obtain ⟨k, cert, bound⟩ := ih prevOdd
      by_cases up : height v = height u + 1
      · exact ⟨k, Vertical.ascend cert edge up, by omega⟩
      · have down : height u = height v + 1 := by omega
        exact ⟨k+1, Vertical.descend cert edge down, by omega⟩

/-- A shortest opposite-parity word has delay exactly one plus twice
the minimum number of descending steps from a horizontal endpoint. -/
theorem minimum_opposite_word
    (zero : height root = 0)
    (shortest : ∀ v, Word E root v (height v))
    (lower : ∀ {v d}, Word E root v d → height v ≤ d)
    (unit : ∀ {v w}, E v w → height w ≤ height v + 1 ∧ height v ≤ height w + 1)
    {v d} (word : Word E root v d) (opposite : d % 2 ≠ height v % 2)
    (minimal : ∀ e, Word E root v e → e % 2 ≠ height v % 2 → d ≤ e) :
    ∃ k, Vertical E height v k ∧ d = height v + 1 + 2*k ∧
      ∀ j, Vertical E height v j → k ≤ j := by
  obtain ⟨k, cert, upper⟩ := vertical_of_word zero lower unit word opposite
  have bound (j : Nat) (hj : Vertical E height v j) :
      d ≤ height v + 1 + 2*j :=
    minimal _ (word_of_vertical shortest hj) (by omega)
  have eq := bound k cert
  exact ⟨k, cert, by omega, fun j hj => by have := bound j hj; omega⟩

#print axioms word_of_vertical
#print axioms vertical_of_word
#print axioms minimum_opposite_word

end MO515077.OppositeParity

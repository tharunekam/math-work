import W868Draft.FiveWordCayleyRamsey
import W868Draft.FiveWordCoordinateCore

namespace W868.FiveWordRamsey

open W868.FiveWordCoordinates

/-- Sampling at the ordered natural numbers below n gives the defined initial segment. -/
private theorem initial_eq_range (x : Vertex) (n : ℕ) :
    initial n x = (List.range n).map (fun i => x i) := by
  apply List.ext_getElem
  · simp [initial]
  · intro i hi hj
    simp [initial]

private theorem row_matches_differences (x y : ℕ → Fin 3) (ids : List ℕ) :
    row x y ids = (differences (ids.map x) (ids.map y)).map coeff := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    simp only [row,List.map_cons,differences,prepend_from_difference]
    by_cases h : x i = y i
    · simp [h,ih]
    · simp [h,ih]

theorem signed_rows_of_positive {x y : Vertex} (h : PositiveVector x y) :
    SignedRow x y ∧ SignedRow y x := by
  obtain ⟨n,beyond,word⟩ := h
  apply signed_of_positive _ _ n beyond
  rw [row_matches_differences,← initial_eq_range x n,← initial_eq_range y n,word]
  rfl

/-- Applies the arbitrary finite column-list obstruction to the actual direct-sum
vertices and the six undirected signed-generator adjacencies. -/
theorem no_four_positiveVectors (certificate : ∀ (qs : List W868.FiveWord.Column)
    (a b c ab ac bc : Bool), W868.FiveWord.words qs ≠ W868.FiveWord.signed a b c ab ac bc)
    {o a b c : Vertex}
    (oa : PositiveVector o a ∨ PositiveVector a o)
    (ob : PositiveVector o b ∨ PositiveVector b o)
    (oc : PositiveVector o c ∨ PositiveVector c o)
    (ab : PositiveVector a b ∨ PositiveVector b a)
    (ac : PositiveVector a c ∨ PositiveVector c a)
    (bc : PositiveVector b c ∨ PositiveVector c b) : False := by
  have directed {x y : Vertex} (adj : PositiveVector x y ∨ PositiveVector y x) :
      SignedRow x y :=
    adj.elim (fun pos => (signed_rows_of_positive pos).1) (fun neg => (signed_rows_of_positive neg).2)
  exact no_four certificate (directed oa) (directed ob) (directed oc)
    (directed ab.symm) (directed ac.symm) (directed bc.symm)

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.signed_rows_of_positive
#print axioms W868.FiveWordRamsey.no_four_positiveVectors

import E19CensusInduction

namespace E19CensusBound
open E19AutomaticExtension E19LayerWitness E19CensusInduction

private theorem start_le (initial : Nat) (xs : List Nat) :
    initial ≤ xs.foldl (fun n m => max n (points m).length) initial := by
  induction xs generalizing initial with
  | nil => exact Nat.le_refl _
  | cons m xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem minimum_three (rows : List Nat) : 3 ≤ minimum rows := start_le 3 rows

/-- Count the rows of each of the two higher possible sizes. -/
def ofSize (s : Nat) (rows : List Nat) : Nat :=
  rows.countP (fun m => (points m).length == s)

theorem profile {rows : List Nat} (legal : Legal rows) :
    loss rows = 2 * rows.length + 3 * ofSize 4 rows + 7 * ofSize 5 rows ∧ loss rows ≤ 23 := by
  induction legal with
  | empty => decide
  | @extend rows m prev bound linear lower upper budget ih =>
    let n := (points m).length
    have low : 3 ≤ n := Nat.le_trans (minimum_three _) lower
    have size : n = 3 ∨ n = 4 ∨ n = 5 := by change n < 6 at upper; omega
    have cost : loss (m :: rows) = n * (n-1) / 2 - 1 + loss rows := by
      simp only [loss,List.map_cons,List.sum_cons,n]
    have count (s : Nat) : ofSize s (m :: rows) = ofSize s rows + (if n == s then 1 else 0) := by
      simp only [ofSize,List.countP_cons,n]
    constructor
    · rw [cost,count 4,count 5,List.length_cons,ih.1]
      rcases size with h | h | h <;> rw [h] <;> simp <;> omega
    · rw [cost]; change loss rows + (n * (n-1) / 2 - 1) ≤ 23 at budget; omega

theorem length_le_eleven {rows : List Nat} (legal : Legal rows) : rows.length ≤ 11 := by
  have h := profile legal
  omega

/-- Eleven certified transitions suffice for every legal original family. -/
theorem complete (catalog : Nat → List (List Nat)) (start : [] ∈ catalog 0)
    (tables : ∀ i < 11, ∀ p ∈ catalog i, ∃ edges,
      E19CensusAdvance.regular p = true ∧ checked p (catalog (i+1)) edges = true)
    {rows : List Nat} (legal : Legal rows) (nd : rows.Nodup) :
    ∃ p ∈ catalog rows.length, E19Unordered.Equivalent 12 rows p :=
  represented catalog 11 start tables legal nd (length_le_eleven legal)

end E19CensusBound
#print axioms E19CensusBound.minimum_three
#print axioms E19CensusBound.profile
#print axioms E19CensusBound.length_le_eleven
#print axioms E19CensusBound.complete

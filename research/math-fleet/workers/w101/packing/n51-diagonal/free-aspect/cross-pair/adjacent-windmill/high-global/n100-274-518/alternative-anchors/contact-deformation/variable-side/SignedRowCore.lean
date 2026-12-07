module
public import Init
public section

namespace W101.SignedRows

/-- Coordinates of one linear contact equation and the exterior boundary. -/
structure Term where
  tile : Int
  boundary : Int
  sign : Int

def weightedSum (value : Term → Int) : List Term → Int
  | [] => 0
  | x :: xs => value x + weightedSum value xs

theorem sum_linear (terms : List Term) (q a : Int) :
    weightedSum (fun j => (q*j.tile+a*j.boundary)*j.sign) terms =
    q*weightedSum (fun j => j.tile*j.sign) terms +
    a*weightedSum (fun j => j.boundary*j.sign) terms := by
  induction terms with
  | nil => simp [weightedSum]
  | cons x xs ih =>
    simp only [weightedSum, ih]
    grind

/-- After the outer side is eliminated, each short side is an integer
witness to this divisibility condition. -/
theorem eliminated_row (terms : List Term) (q d a s k : Int)
    (exterior : weightedSum (fun j => j.boundary*j.sign) terms = q*s)
    (tile : a*s+weightedSum (fun j => j.tile*j.sign) terms = d*(2*k+1)) :
    2*d*q ∣ weightedSum (fun j => (q*j.tile+a*j.boundary)*j.sign) terms - q*d := by
  refine ⟨k, ?_⟩
  rw [sum_linear, exterior]
  grind

end W101.SignedRows
#print axioms W101.SignedRows.sum_linear
#print axioms W101.SignedRows.eliminated_row

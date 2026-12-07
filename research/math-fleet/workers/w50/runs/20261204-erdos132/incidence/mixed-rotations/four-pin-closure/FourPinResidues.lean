import Init

namespace Erdos132.FourPinResidues

def rows : List (List Int × Nat × Nat) := [
  ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 2, 121),
  ([3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0], 6, 192),
  ([3, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], 6, 50),
  ([11, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, -2, 0, 0, 0, -4, 0, 0, 0, -3, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0], 15, 102),
  ([4, 0, 0, 0, -2, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 3, 0, 0, 0, -1, 0, 0, 0, -5, 0, 0, 0], 15, 140),
  ([7, 0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, -1, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0], 15, 112),
  ([8, 0, 0, 0, -4, 0, 0, 0, -2, 0, 0, 0, -1, 0, 0, 0, -2, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0], 15, 130)
]

/-- Evaluation in the power basis under ζ₁₂₀ ↦ 3 modulo 241. -/
def evaluated (a : List Int) : Nat :=
  a.foldr (fun c z => ((c % 241).toNat+3*z)%241) 0

def lifted (r : List Int × Nat × Nat) : Bool :=
  decide (0 < r.2.1 % 241) && (evaluated r.1 == r.2.1*r.2.2 % 241)

def difference (x y : Nat) : Nat := (x+241-y%241)%241

/-- Determinant from the original unscaled circle equations, evaluated modulo 241. -/
def det241 (x h k : Nat) : Nat :=
  let p := difference x h
  let q := difference x k
  let P := (p*p+2*134)%241
  let Q := (q*q+2*134)%241
  let a := (q*P)%241
  let b := difference (2*p*Q%241) a
  let c := (p*q)%241
  difference ((3*a*a+b*b)%241) (4*c*c%241)

def entries : List (List Nat) :=
  rows.map fun r => [det241 r.2.2 161 161, det241 r.2.2 161 81,
    det241 r.2.2 81 161, det241 r.2.2 81 81]

theorem primitive120 :
    3^120 % 241 = 1 ∧ 3^60 % 241 ≠ 1 ∧ 3^40 % 241 ≠ 1 ∧
    3^24 % 241 ≠ 1 := by decide

theorem inverses : 3*161 % 241=1 ∧ 3*81%241=2 ∧ 9*134%241=1 := by decide

theorem reductions : rows.all lifted = true := by decide

theorem complete_table : entries =
    [[8,85,85,8], [41,63,63,198], [198,63,63,41],
    [154,53,53,174], [174,53,53,154], [62,192,192,41], [41,192,192,62]] := by decide

theorem all_nonzero : entries.all (fun r => r.all (fun a => a != 0))=true := by decide

end Erdos132.FourPinResidues

#print axioms Erdos132.FourPinResidues.primitive120
#print axioms Erdos132.FourPinResidues.reductions
#print axioms Erdos132.FourPinResidues.complete_table
#print axioms Erdos132.FourPinResidues.all_nonzero

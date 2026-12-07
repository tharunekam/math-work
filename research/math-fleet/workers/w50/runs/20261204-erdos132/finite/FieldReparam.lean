module
prelude
public import Init
public section

namespace Erdos132.FieldReparam

/-- Coefficients are stored in ascending order. This recurrence returns the full
padded coefficient list of p(aX+b), including any final zero coefficients. -/
@[expose] def affine (a b : Int) : List Int → List Int
  | [] => []
  | c::cs =>
    let t := affine a b cs
    List.zipWith (·+·) (c::t.map (a*·)) (t.map (b*·) ++ [0])

theorem length_affine (a b : Int) (p : List Int) : (affine a b p).length=p.length := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp [affine,ih]

structure Change where
  dilation : Int
  shift : Int
  divisor : Int
  original : List Int
  normalized : List Int
  oldPalette : List (List Int)
  newPalette : List (List Int)

@[expose] def factorScale (r : Change) : Int := r.dilation^(r.normalized.length-1)
@[expose] def Change.check (r : Change) : Bool :=
  decide (0<r.dilation ∧ 0<r.divisor ∧ r.oldPalette.length=4 ∧ r.newPalette.length=4 ∧
    affine r.dilation r.shift r.original=r.normalized.map (factorScale r*·) ∧
    r.oldPalette.map (affine r.dilation r.shift) =
      r.newPalette.map (fun p => p.map (r.divisor*·)))

end Erdos132.FieldReparam
#print axioms Erdos132.FieldReparam.length_affine

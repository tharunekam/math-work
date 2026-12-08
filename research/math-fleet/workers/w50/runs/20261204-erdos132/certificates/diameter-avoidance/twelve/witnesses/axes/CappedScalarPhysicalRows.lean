prelude
import CappedRowValues

namespace Erdos132.CappedSparseRows.Scalar
open Erdos132.FourCoefficient
open Erdos132.FourCoefficient.Scalar (eval equation)
open Erdos132.ObserverChordPolynomial (dist2)
open Lean.Grind
variable {R : Type u} [Field R]

/-- Any measured seven-site chart in two coordinates satisfies all thirteen
sparse row polynomials at its observer, in the same distance normalization. -/
theorem physical_rows (c : Shape) (w : Nat) (t X Y s : R)
    (root : equation (modulus c) t=0) (P : Fin 7 → R × R) (z : R × R)
    (edges : ∀ i j : Fin 7, eval (edge c i.val j.val) t = dist2 (P i) (P j)/s)
    (spokes : ∀ i : Fin 7, linearValue t X Y (star c w i.val) = dist2 z (P i)/s)
    (j : Nat) (hj : j < 13) :
    value t X Y (row c w j (frame c w))=0 := by
  by_cases small : j < 12
  · let k : Fin 7 := ⟨3+j/3,by omega⟩
    have gone : linearValue t X Y (line c w k.val (frame c w))=0 := by
      rw [affine_value c w k.val t X Y root]
      simpa only [←edges,←spokes] using ObserverGramRows.source_row (P 0) (P 1) (P 2) (P k) z s
    let basis := match j%3 with
      | 0 => con (constant 1)
      | 1 => linX
      | _ => linY
    have closedB : ClosedLinear (modulus c) basis := by
      dsimp only [basis]
      split <;> first
        | exact PhysicalClosure.con_closed (constant_closed ..)
        | exact PhysicalClosure.x_closed _
        | exact PhysicalClosure.y_closed _
    simp only [row,if_pos small]
    change value t X Y (prod (modulus c) (line c w k.val (frame c w)) basis)=0
    rw [value_prod root X Y _ _ closedB,gone,Semiring.zero_mul]
  · simp only [row,if_neg small]
    rw [norm_value c w t X Y root]
    simpa only [←edges,←spokes] using ObserverGramRows.norm_row (P 0) (P 1) (P 2) z s

end Erdos132.CappedSparseRows.Scalar
#print axioms Erdos132.CappedSparseRows.Scalar.physical_rows

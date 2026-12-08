prelude
import CappedMeasuredObserverObstruction
import CappedPhysicalRelabel
import CappedScalarPhysicalRows

namespace Erdos132.CappedAxisWords
open Lean.Grind
open Erdos132.CappedSparseRows
open Erdos132.ObserverChordPolynomial (dist2)

/-- No noncentral observer satisfying the normalized metric, distinct radius
labels, and active-word assumptions can realize the hex or hept chart. -/
theorem no_measured_coordinate_chart {R : Type u} [Field R] [IsCharP R 0]
    {S : Type v} (coordinate : S → Fin 2 → R) (d : S → S → R)
    (extensional : ∀ p q, (∀ i,coordinate p i=coordinate q i) → p=q)
    (formula : ∀ p q, d p q =
      (coordinate p 0-coordinate q 0)^2+(coordinate p 1-coordinate q 1)^2)
    (c : Shape) (w : Nat) (bound : w < radix c ^ 7) (activeWord : active c w = true)
    (P : Fin 7 → S) (o z : S) (noncentral : z ≠ o)
    (distinct : ∀ {i j}, P i = P j → i = j)
    (circle : ∀ i j : Fin 7, (c = .hex → i.val ≠ 0) → (c = .hex → j.val ≠ 0) →
      d o (P i) = d o (P j))
    (colors : ∀ i j : Fin 7, digit c w i.val = digit c w j.val ↔ d z (P i) = d z (P j))
    (t s X Y : R) (hs : s ≠ 0) (root : FourCoefficient.Scalar.equation (modulus c) t = 0)
    (normalized : ∀ i j : Fin 7, FourCoefficient.Scalar.eval (edge c i.val j.val) t = d (P i) (P j)/s)
    (spokes : ∀ i : Fin 7, Scalar.linearValue t X Y (star c w i.val) = d z (P i)/s)
    (x0 : X ≠ 0) (y0 : Y ≠ 0) (x1 : X ≠ 1) (y1 : Y ≠ 1) :
    False := by
  obtain ⟨index,g,j,hi,hg,hj,digits,violated⟩ := measured_observer_obstruction
    coordinate d extensional formula c w bound activeWord P o z noncentral distinct
    circle colors t s X Y hs root normalized x0 y0 x1 y1
  let xy (p : S) : R × R := (coordinate p 0,coordinate p 1)
  have metric (p q : S) : dist2 (xy p) (xy q) = d p q := (formula p q).symm
  let Q (i : Fin 7) := xy (P (inverseSite c g i))
  have recovered (i k : Fin 7) : FourCoefficient.Scalar.eval (edge c i.val k.val) t =
      dist2 (Q i) (Q k)/s := by
    change FourCoefficient.Scalar.eval (edge c i.val k.val) t =
      dist2 (xy (P (inverseSite c g i))) (xy (P (inverseSite c g k)))/s
    rw [←(inverse_geometry c g hg i k).2,metric,normalized]
  have seen (i : Fin 7) : Scalar.linearValue t X Y (star c (representative c index) i.val) =
      dist2 (xy z) (Q i)/s := by
    have digitEq := digits (inverseSite c g i).val (inverseSite c g i).isLt
    rw [(inverse_geometry c g hg i i).1] at digitEq
    rw [spoke_eq_of_digit c _ _ _ _ digitEq.symm]
    change Scalar.linearValue t X Y (star c w (inverseSite c g i).val) =
      dist2 (xy z) (xy (P (inverseSite c g i)))/s
    rw [metric,spokes]
  exact violated (Scalar.physical_rows c (representative c index) t X Y s root Q (xy z)
    recovered seen j hj)

end Erdos132.CappedAxisWords
#print axioms Erdos132.CappedAxisWords.no_measured_coordinate_chart

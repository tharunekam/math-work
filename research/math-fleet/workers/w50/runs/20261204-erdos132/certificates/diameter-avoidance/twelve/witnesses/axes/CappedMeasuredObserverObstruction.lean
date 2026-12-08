prelude
import CappedMeasuredObserverCertificate
import CappedChordNormFaithfulness
import CappedRepresentativeObstruction

namespace Erdos132.CappedAxisWords
open Lean.Grind
open Erdos132.CappedSparseRows

/-- Every actual noncentral observer which matches the fixed squared-distance chart
has a relabelled representative at which a specific one of the thirteen equations fails. -/
theorem measured_observer_obstruction {R : Type u} [Field R] [IsCharP R 0]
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
    (x0 : X ≠ 0) (y0 : Y ≠ 0) (x1 : X ≠ 1) (y1 : Y ≠ 1) :
    ∃ index group j, index < (representatives c).size ∧ group < (actions c).size ∧ j < 13 ∧
      (∀ k, k < 7 → digit c w k = digit c (representative c index) (relabel c group k)) ∧
      Scalar.value t X Y (row c (representative c index) j (frame c (representative c index))) ≠ 0 := by
  let q (i j : Fin 7) := FourCoefficient.Scalar.eval (edge c i.val j.val) t
  have measured (i j k l : Fin 7) : CappedAxisMasks.parallel c i.val j.val k.val l.val ↔
      (q i l+q j k-(q i k+q j l))*(q i l+q j k-(q i k+q j l))=4*(q i j*q k l) := by
    rw [CappedChordNorm.parallel_iff_evaluated c i j k l t root]
    change (q i l+q j k-(q i k+q j l))^2=4*q i j*q k l ↔ _
    grind only
  obtain ⟨index,group,_,hi,hg,digits,_,_,_⟩ := measured_observer_certificate coordinate d
    extensional formula c w bound activeWord P o z noncentral distinct circle colors q s hs normalized measured
  have incompatible := no_representative_rows c index hi t X Y root x0 y0 x1 y1
  classical
  by_contra noViolation
  apply incompatible
  intro j hj
  by_contra failed
  exact noViolation ⟨index,group,j,hi,hg,hj,digits,failed⟩

end Erdos132.CappedAxisWords
#print axioms Erdos132.CappedAxisWords.measured_observer_obstruction

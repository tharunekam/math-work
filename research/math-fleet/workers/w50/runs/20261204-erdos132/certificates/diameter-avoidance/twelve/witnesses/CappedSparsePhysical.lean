import CappedSparseRowProjection
import CappedStarGeometry

namespace Erdos132.CappedStar.SparseProjection
open Erdos132
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.CappedStarGeometry (affineRow normRow)

private theorem affine_value (c : Kind) (w i : Nat) (t X Y : ℝ) (hr : equation (modulus c) t=0) :
    lval t X Y (constraint c w i)=affineRow
      (ev t (base c 0 1)) (ev t (base c 0 2)) (ev t (base c 1 2))
      (ev t (base c 0 i)) (ev t (base c 1 i)) (ev t (base c 2 i))
      (lval t X Y (value c w 0)) (lval t X Y (value c w 1))
      (lval t X Y (value c w 2)) (lval t X Y (value c w i)) := by
  simp only [constraint,frame,lplus,lscale hr,lminus,lconst,ev_scaled,ev_minus,ev_plus,ev_times hr,
    affineRow,pow_two,Int.cast_ofNat]
  ring

private theorem norm_value (c : Kind) (w : Nat) (t X Y : ℝ) (hr : equation (modulus c) t=0) :
    qval t X Y (normConstraint c w)=normRow
      (ev t (base c 0 1)) (ev t (base c 0 2)) (ev t (base c 1 2))
      (lval t X Y (value c w 0)) (lval t X Y (value c w 1)) (lval t X Y (value c w 2)) := by
  simp only [normConstraint,frame,qsub,qadd,qscale hr,prod_value hr,lplus,lminus,lconst,ev_integer,
    ev_scaled,ev_minus,ev_plus,ev_times hr,normRow,pow_two,Int.cast_ofNat]
  ring

/-- An observer at a symmetry representative contradicted by a verified sparse
identity cannot realize its seven spokes. This uses the thirteen physical
Gram row equations and one of the four nonvanishing target monomials. -/
theorem no_certified_star (c : Kind) (w : Nat) (certificate : CappedSparseRows.Certificate)
    (kind_eq : certificate.chart = chart c) (word_eq : certificate.observer = w)
    (verified : CappedSparseRows.verify certificate = true)
    (t X Y s : ℝ) (P : Fin 7 → Plane) (p : Plane)
    (hr : equation (modulus c) t = 0) (irr : Irreducible (modulusPoly (modulus c)))
    (x0 : X ≠ 0) (y0 : Y ≠ 0) (x1 : X ≠ 1) (y1 : Y ≠ 1)
    (oldPairs : ∀ i j : Fin 7, ev t (base c i.val j.val) = sqDist (P i) (P j)/s)
    (spokes : ∀ i : Fin 7, lval t X Y (value c w i.val) = sqDist p (P i)/s) : False := by
  apply CappedSparseRows.reject_witness certificate verified t X Y
  · simpa only [kind_eq,chart_modulus] using hr
  · simpa only [kind_eq,chart_modulus] using irr
  · rw [kind_eq]
    exact target_nonzero c certificate.goal t X Y hr x0 y0 x1 y1
  · intro i _
    rw [kind_eq,word_eq]
    apply row_vanishes c w i t X Y hr
    · intro j _ hj
      let a : Fin 7 := ⟨j,hj⟩
      rw [affine_value c w j t X Y hr]
      simpa only [←oldPairs,←spokes] using Erdos132.CappedStarGeometry.source_row
        (P 0) (P 1) (P 2) (P a) p s
    · rw [norm_value c w t X Y hr]
      simpa only [←oldPairs,←spokes] using Erdos132.CappedStarGeometry.norm_row
        (P 0) (P 1) (P 2) p s

end Erdos132.CappedStar.SparseProjection
#print axioms Erdos132.CappedStar.SparseProjection.no_certified_star

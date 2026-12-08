import CappedStarArchive
import CappedStarGeometry

namespace Erdos132.CappedStar
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.CappedStarGeometry (affineRow normRow)

theorem affine_value (c : Kind) (w i : Nat) (t X Y : ℝ) (hr : equation (modulus c) t=0) :
    lval t X Y (constraint c w i)=affineRow
      (ev t (base c 0 1)) (ev t (base c 0 2)) (ev t (base c 1 2))
      (ev t (base c 0 i)) (ev t (base c 1 i)) (ev t (base c 2 i))
      (lval t X Y (value c w 0)) (lval t X Y (value c w 1))
      (lval t X Y (value c w 2)) (lval t X Y (value c w i)) := by
  simp only [constraint,frame,lplus,lscale hr,lminus,lconst,ev_scaled,ev_minus,ev_plus,ev_times hr,
    affineRow,pow_two,Int.cast_ofNat]
  ring

theorem norm_value (c : Kind) (w : Nat) (t X Y : ℝ) (hr : equation (modulus c) t=0) :
    qval t X Y (normConstraint c w)=normRow
      (ev t (base c 0 1)) (ev t (base c 0 2)) (ev t (base c 1 2))
      (lval t X Y (value c w 0)) (lval t X Y (value c w 1)) (lval t X Y (value c w 2)) := by
  simp only [normConstraint,frame,qsub,qadd,qscale hr,prod_value hr,lplus,lminus,lconst,ev_integer,
    ev_scaled,ev_minus,ev_plus,ev_times hr,normRow,pow_two,Int.cast_ofNat]
  ring

/-- Physical transport through the archived symmetry representatives. -/
theorem no_star (c : Kind) (w : Nat) (t X Y s : ℝ) (P : Fin 7→Plane) (p : Plane)
    (hr : equation (modulus c) t=0) (irr : Irreducible (modulusPoly (modulus c)))
    (bound : w<radix c^7) (active : eligible c w=true)
    (x0 : X≠0) (y0 : Y≠0) (xo : X≠ev t (old c 0)) (yo : Y≠ev t (old c 0))
    (oldPairs : ∀ i j : Fin 7,ev t (base c i.val j.val)=sqDist (P i) (P j)/s)
    (star : ∀i : Fin 7,lval t X Y (value c w i.val)=sqDist p (P i)/s) : False := by
  obtain ⟨v,k,checked,eligibleV,same⟩ := classified c w bound active
  let F:=action c k.val
  have core (i j : Fin 7) : ev t (base c i.val j.val)=sqDist (P (F i)) (P (F j))/s := by
    rw [←preserves c k i j]
    exact oldPairs (F i) (F j)
  have observed (i : Fin 7) : lval t X Y (value c v i.val)=sqDist p (P (F i))/s := by
    have equality : value c v i.val=value c w (F i).val := by
      unfold value
      rw [same i]
    rw [equality]
    exact star (F i)
  apply reject c v t X Y hr irr eligibleV checked x0 y0 xo yo
  · intro i hi
    have lt : i<7 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
    let a : Fin 7 := ⟨i,lt⟩
    rw [affine_value c v i t X Y hr]
    simpa only [←core,←observed] using Erdos132.CappedStarGeometry.source_row
      (P (F 0)) (P (F 1)) (P (F 2)) (P (F a)) p s
  · rw [norm_value c v t X Y hr]
    simpa only [←core,←observed] using Erdos132.CappedStarGeometry.norm_row
      (P (F 0)) (P (F 1)) (P (F 2)) p s

end Erdos132.CappedStar
#print axioms Erdos132.CappedStar.no_star

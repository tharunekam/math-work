import CappedSparsePhysical
import CappedAxisCoverage
import CappedAxisWitnessArchive
import CappedStarBank

namespace Erdos132.CappedStar.SparseProjection
open Erdos132
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane sqDist)

private def inverseAction (c : Kind) (g : Nat) : Fin 16 :=
  let permutations : Array Nat := match c with
    | .hex => #[0,1,2,6,4,5,3,7,8,10,9,11]
    | .hept => #[0,1,2,4,3,5,6,12,8,11,10,9,7,13]
  ⟨permutations.getD g 0 % 16,Nat.mod_lt _ (by decide)⟩

private theorem recovered_label (c : Kind) (g : Fin 16) (i : Fin 7)
    (bound : g.val < (CappedAxisWords.actions (chart c)).size) :
    CappedAxisWords.relabel (chart c) g.val (action c (inverseAction c g.val).val i).val =
      i.val := by
  cases c <;> revert g i <;> decide +kernel

private theorem digit_chart (c : Kind) (w i : Nat) :
    CappedAxisWords.digit (chart c) w i = digit c w i := by cases c <;> rfl

/-- The shortened physical observer theorem. Every active word compatible
with the measured chord equalities is carried by a genuine distance
symmetry to a representative whose verified row identity is impossible. -/
theorem no_circular_star (c : Kind) (w : Nat) (t X Y s : ℝ) (P : Fin 7 → Plane) (p : Plane)
    (root : equation (modulus c) t = 0) (irr : Irreducible (modulusPoly (modulus c)))
    (bound : w < CappedAxisWords.radix (chart c)^7)
    (active : CappedAxisWords.active (chart c) w = true)
    (mirror : CappedAxisWords.Mirrors (chart c) w)
    (x0 : X ≠ 0) (y0 : Y ≠ 0) (x1 : X ≠ 1) (y1 : Y ≠ 1)
    (oldPairs : ∀ i j : Fin 7, ev t (base c i.val j.val) = sqDist (P i) (P j)/s)
    (spokes : ∀ i : Fin 7, lval t X Y (value c w i.val) = sqDist p (P i)/s) : False := by
  obtain ⟨index,g,hit⟩ := CappedAxisWords.covers (chart c) w bound active mirror
  obtain ⟨hi,hg,digits⟩ := CappedAxisWords.matches_spec (chart c) w index g hit
  obtain ⟨cert,kind_eq,word_eq,verified⟩ := CappedAxisWords.representative_witness (chart c) index hi
  let v := CappedAxisWords.representative (chart c) index
  have size : (CappedAxisWords.actions (chart c)).size ≤ 16 := by cases c <;> decide
  let gid : Fin 16 := ⟨g,by omega⟩
  let rev := inverseAction c g
  let F := action c rev.val
  have core (i j : Fin 7) : ev t (base c i.val j.val) = sqDist (P (F i)) (P (F j))/s := by
    rw [←preserves c rev i j]
    exact oldPairs (F i) (F j)
  have colors (i : Fin 7) : digit c v i.val = digit c w (F i).val := by
    have h := digits (F i).val (F i).isLt
    have back : CappedAxisWords.relabel (chart c) g (F i).val = i.val :=
      recovered_label c gid i hg
    rw [back,digit_chart,digit_chart] at h
    exact h.symm
  have observed (i : Fin 7) : lval t X Y (value c v i.val) = sqDist p (P (F i))/s := by
    have same : value c v i.val = value c w (F i).val := by unfold value; rw [colors i]
    rw [same]
    exact spokes (F i)
  exact no_certified_star c v cert kind_eq word_eq verified t X Y s
    (fun i => P (F i)) p root irr x0 y0 x1 y1 core observed

end Erdos132.CappedStar.SparseProjection
#print axioms Erdos132.CappedStar.SparseProjection.no_circular_star

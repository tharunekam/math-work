import NonagonMeasured
import NonagonArchive
import OddDiameterPhysical

namespace Erdos132.NonagonGram
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.OddDiameterPhysical (site coords)

private def doubled (i : Site) : ZMod 9 := 2*(i.val : ZMod 9)
private def halved (z : ZMod 9) : Site := Fin.ofNat 9 (5*z.val)
private def doubleEquiv : Site ≃ ZMod 9 where
  toFun := doubled
  invFun := halved
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem coords_sq (a b : Plane) :
    Erdos132.OddDiameterChords.sq (coords a) (coords b)=(dist a b)^2 := by
  rw [Erdos132.DiameterArc.dist_sq_coords]
  simp only [Erdos132.OddDiameterChords.sq,Erdos132.OddDiameterChords.q,coords,
    Prod.fst_sub,Prod.snd_sub]
  ring

/-- A spanning cycle of nine actual planar diameters cannot determine
exactly five distances. No classification of convex nonagons is assumed. -/
theorem diameter_cycle_ne_five (E : Finset Plane) (D : ℝ) (p : ZMod 9 ≃ ↥E)
    (edge : ∀ i : ZMod 9,dist (p i : Plane) (p (i+1) : Plane)=D)
    (upper : ∀ u∈E,∀ v∈E,dist u v≤D) : (spectrum E).card≠5 := by
  let P := doubleEquiv.trans p
  let X (i : Site) : Plane := P i
  have cycle := Erdos132.OddDiameterPhysical.physical_cycle (m:=4) p D edge upper
  have startIndex : ∀ i : Site,((2*(i.val:ℤ) : ℤ) : ZMod 9)=doubled i := by decide +kernel
  have forwardIndex : ∀ (i : Site) (t : Fin 5),
      ((2*(i.val:ℤ)+2*(t.val:ℤ) : ℤ) : ZMod 9)=doubled (advance i t.val) := by decide +kernel
  have reverseIndex : ∀ (i : Site) (t : Fin 5),
      ((2*(i.val:ℤ)-2*(t.val:ℤ) : ℤ) : ZMod 9)=doubled (reverseSite i t.val) := by decide +kernel
  have start (i : Site) : site (m:=4) p (2*(i.val:ℤ))=X i :=
    congrArg (fun j : ZMod 9 => (p j : Plane)) (startIndex i)
  have atPosition (i : Site) (b : Bool) (t : Fin 5) :
      site (m:=4) p (Erdos132.OddDiameterFibers.position (2*(i.val:ℤ)) b t.val) =
        X (if b then advance i t.val else reverseSite i t.val) := by
    cases b
    · exact congrArg (fun j : ZMod 9 => (p j : Plane)) (reverseIndex i t)
    · exact congrArg (fun j : ZMod 9 => (p j : Plane)) (forwardIndex i t)
  have inc (i : Site) (b : Bool) (k : Fin 3) :
      dist (X i) (X (if b then advance i (k.val+1) else reverseSite i (k.val+1))) <
      dist (X i) (X (if b then advance i (k.val+2) else reverseSite i (k.val+2))) := by
    let a : Fin 5 := ⟨k.val+1,by omega⟩
    let z : Fin 5 := ⟨k.val+2,by omega⟩
    have incSq := Erdos132.OddDiameterFibers.next_radius (m:=4) (by decide) cycle
      (2*(i.val:ℤ)) b a.val (by dsimp [a]; omega) (by dsimp [a]; omega)
    change Erdos132.OddDiameterChords.sq (coords (site (m:=4) p (2*(i.val:ℤ))))
      (coords (site (m:=4) p (Erdos132.OddDiameterFibers.position (2*(i.val:ℤ)) b a.val))) <
      Erdos132.OddDiameterChords.sq (coords (site (m:=4) p (2*(i.val:ℤ))))
      (coords (site (m:=4) p (Erdos132.OddDiameterFibers.position (2*(i.val:ℤ)) b z.val))) at incSq
    rw [coords_sq,coords_sq,start,atPosition,atPosition] at incSq
    exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp incSq
  have lastIndex : ∀ i : Site,doubled (advance i 4)+1=doubled i := by decide +kernel
  apply five_impossible_of_rejection (@all_codes) P D upper
  · intro i k
    exact inc i true k
  · intro i k
    exact inc i false ⟨k.val,by omega⟩
  · intro i
    have v := edge (doubled (advance i 4))
    rw [lastIndex] at v
    exact (dist_comm _ _).trans v

end Erdos132.NonagonGram
#print axioms Erdos132.NonagonGram.diameter_cycle_ne_five

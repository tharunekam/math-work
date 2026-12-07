import NearConvexCore
import ConvexRigidityPublished

namespace Erdos132.NearConvex

open Finset
open CircleIncidence (Plane)
open TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

private theorem circle_from_arc {N k : ℕ} {C : Finset Plane} (h : E51.IsRegularArc N k C) :
    ∃ o : Plane, ∃ r : ℝ, 0<r ∧ ∀p∈C,dist o p=r := by
  obtain ⟨o,r,theta,positive,coords⟩ := h
  refine ⟨o,r,positive,?_⟩
  intro p hp
  obtain ⟨j,_range,hx,hy⟩ := (coords p).mp hp
  let phi := theta+2*Real.pi*j/N
  change p 0=o 0+r*Real.cos phi at hx
  change p 1=o 1+r*Real.sin phi at hy
  have identity : dist o p ^ 2=r^2 := by
    rw [E51.ec_dist_sq,hx,hy]
    calc
      _ = r^2*((Real.sin phi)^2+(Real.cos phi)^2) := by ring
      _ = r^2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have equal := congrArg Real.sqrt identity
  simpa only [Real.sqrt_sq (dist_nonneg o p),Real.sqrt_sq positive.le] using equal

/-- Altman and Fishburn's equality classifications as supplied by the independent
public E-155 Lean source. In the strict-inequality even case, erasing one vertex
lets the odd theorem suffice even without importing a separate lower-bound proof. -/
theorem convex_core : ConvexCircleCore := by
  classical
  intro C hc large few
  rcases Nat.even_or_odd C.card with even | odd
  · by_cases exactSize : (spectrum C).card=C.card/2
    · rcases E133.rEven C hc even large exactSize with regular | missing
      · exact ⟨C,fun ⦃x⦄ hx => hx,by omega,circle_from_arc regular⟩
      · exact ⟨C,fun ⦃x⦄ hx => hx,by omega,circle_from_arc missing⟩
    · obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0<C.card)
      let D := C.erase p
      have sub : D⊆C := Finset.erase_subset _ _
      have size : D.card=C.card-1 := Finset.card_erase_of_mem hp
      have oddD : Odd D.card := by
        obtain ⟨j,hj⟩ := even
        exact ⟨j-1,by omega⟩
      have lower := Finset.card_le_card (spectrum_mono sub)
      have arc := E51.R_odd_regular D (extreme_mono sub hc) oddD (by omega)
        (show (spectrum D).card ≤ D.card/2 by omega)
      exact ⟨D,sub,by omega,circle_from_arc arc⟩
  · exact ⟨C,fun ⦃x⦄ hx => hx,by omega,
      circle_from_arc (E51.R_odd_regular C hc odd (by omega) few)⟩

theorem two_rare_almost_convex (A C : Finset Plane) (min : 5≤A.card)
    (sub : C⊆A) (large : A.card≤C.card+1) (strict : extreme C) :
    2≤(rareDistances A).card := two_rare_of_convex_core convex_core A C min sub large strict

#print axioms convex_core
#print axioms two_rare_almost_convex

end Erdos132.NearConvex

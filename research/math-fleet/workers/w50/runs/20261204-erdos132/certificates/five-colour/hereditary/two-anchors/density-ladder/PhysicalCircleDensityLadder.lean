import KneserAngular
import CirclePhaseReconstruction

namespace Erdos132.PhysicalCircleDensityLadder
open Finset CircleRootEnclosure
open CircleIncidence (Plane)
open TwoRingGeometry (spectrum)
open TwoPhaseCircle (grid)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical Pointwise

/-- For every k, a circle containing more than (k+1)/(2k+1) of the ambient
points reconstructs into at most k equal regular polygons when at most one
ambient distance is rare. The full angular quotient and complete chord
spectrum are preserved. At the last allowed number of polygons, the
difference in ambient order and all missing vertices share one defect bound. -/
theorem reconstruct {A B : Finset Plane} {o : Plane} {r : ℝ} (sub : B⊆A)
    {k : ℕ} (size : 2≤A.card) (heavy : A.card+3≤2*B.card)
    (threshold : (k+1)*A.card<(2*k+1)*B.card) (hr : 0<r)
    (circle : ∀y∈B,dist o y=r) (rare : (rareDistances A).card≤1) :
    ∃(m : ℕ) (hm : 0<m) (T : Finset ℂˣ) (C : Finset Plane) (u : ↥T → ℂˣ),
      T.card≤k ∧ B⊆C ∧ C.card=T.card*m ∧ spectrum B=spectrum C ∧
      (units B o/units B o).card=(2*T.card-1)*m ∧
      (∀i, ‖(u i:ℂ)‖=r ∧ (u i)^m=i.val) ∧
      (∀i j, i≠j→Disjoint (grid m hm o (u i)) (grid m hm o (u j))) ∧
      C=univ.biUnion (fun i : ↥T=>grid m hm o (u i)) ∧
      (T.card=k → (k+1)*(A.card-(units B o/units B o).card)
        +(2*k+1)*(C.card-B.card)<m) := by
  classical
  let X:=units B o
  let Q:=X/X
  have cardX : X.card=B.card := units_card hr circle
  have nonempty : X.Nonempty := card_pos.mp (by omega)
  have cap : Q.card≤A.card := TwoPhaseCircle.order_le_ambient sub size heavy hr circle rare
  obtain ⟨H,ft,stable,kneser⟩:=KneserAngular.exists_stabilizer X nonempty
  letI:=ft
  let m:=Fintype.card H
  let T:=X.image (fun x=>x^m)
  let b:=(Q.image (fun x=>x^m)).card
  have hm : 0<m:=Fintype.card_pos
  have small : Q.card<2*X.card := by omega
  have crit:=AngularStabilizer.critical H X stable kneser small
  change b+1=2*T.card ∧ Q.card=b*m ∧ (AngularStabilizer.fill H X).card=T.card*m ∧ _ at crit
  obtain ⟨odd,ord,filled,_⟩:=crit
  have room:=card_le_card (AngularStabilizer.sub_fill H X)
  rw [filled,cardX] at room
  have top : b*m≤A.card := by rw [←ord];exact cap
  have cut:=CircleDensityLadder.at_most odd top room threshold
  obtain ⟨C,u,subC,sizeC,old,sizes,dist,shape⟩:=CirclePhaseReconstruction.reconstruct H hr circle stable
  have bout : b=2*T.card-1 := by omega
  refine ⟨m,hm,T,C,u,cut,subC,sizeC,old,by rw [←bout];exact ord,sizes,dist,shape,?_⟩
  intro eq
  have oddK : b+1=2*k := by rwa [←eq]
  have roomK : B.card≤k*m := by rwa [←eq]
  have limit:=CircleDensityLadder.defect oddK top roomK threshold
  rw [ord,sizeC,eq]
  exact limit

/-- A quantitative two-polygon theorem throughout the strict three-fifths
range for ambient orders at least ten. -/
theorem three_fifths {A B : Finset Plane} {o : Plane} {r : ℝ} (sub : B⊆A)
    (size : 10≤A.card) (dense : 3*A.card<5*B.card) (hr : 0<r)
    (circle : ∀y∈B,dist o y=r) (rare : (rareDistances A).card≤1) :
    ∃(m : ℕ) (hm : 0<m) (T : Finset ℂˣ) (C : Finset Plane) (u : ↥T → ℂˣ),
      T.card≤2 ∧ B⊆C ∧ C.card=T.card*m ∧ spectrum B=spectrum C ∧
      (∀i j, i≠j→Disjoint (grid m hm o (u i)) (grid m hm o (u j))) ∧
      C=univ.biUnion (fun i : ↥T=>grid m hm o (u i)) ∧
      (T.card=2 → 3*(A.card-3*m)+5*(C.card-B.card)<m) := by
  obtain ⟨m,hm,T,C,u,cut,subC,cap,old,ord,_,dis,shape,loss⟩:=
    reconstruct sub (k:=2) (by omega) (by omega) (by simpa using dense) hr circle rare
  refine ⟨m,hm,T,C,u,cut,subC,cap,old,dis,shape,?_⟩
  intro eq
  have result:=loss eq
  rw [ord,eq] at result
  simpa using result

end Erdos132.PhysicalCircleDensityLadder
#print axioms Erdos132.PhysicalCircleDensityLadder.reconstruct
#print axioms Erdos132.PhysicalCircleDensityLadder.three_fifths

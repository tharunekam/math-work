import ConicOriginalNormalizedTwelve
import ConicSignedExceptionalSoundness
import ConicCartesianPhysical

namespace Erdos132.ConicTwelve
open Erdos132.ConicGram (Family)
open Erdos132.ConicFrame (Diagram xrow yrow)
open Erdos132.RealRootCover (val)
open Erdos132.ConicParameterCover (Packet certified)
open Erdos132.ObserverPatterns (NoCappedTwelve vertices pairs arrangementLabels)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (digit)

/-- An exceptional parameter root, with its individual registered observer
models certified, excludes the entire original attained-diameter arrangement.
The ambient points and radii are supplied in their original coordinates. -/
theorem signed_exceptional_original_twelve (F : Family) (C : Diagram) (g : Packet)
    (models : List ConicFiber.Model) (cover : certified g=true)
    (aligned : ConicFiber.complete g models=true)
    (fine : ∀ m∈models,ConicFiber.signedPins C m.fiber=true)
    (closed : ∀ m∈models,NoCappedTwelve ⟨F.sourceWord,m.fiber.centers⟩)
    (sites : Nat → Plane) (r : Nat → ℝ) (s : Fin 5 → Nat → Nat) (m : Fin 5 → Fin 5 → Nat)
    (t B : ℝ) (U V : Nat → ℝ) (bpos : 0<B) (qn : val t C.common≠0) (root : val t g.p=0)
    (pins : ∀ i,i<7 → val t (xrow C i)=3*val t C.common*U i ∧
      val t (yrow C i)=3*val t C.common*V i)
    (metric : ∀ i j,(U i-U j)^2+(U i-U j)*(V i-V j)+(V i-V j)^2=sqDist (sites i) (sites j)/B)
    (positive : ∀ c,c<6 → 0<r c)
    (core : ∀ i j,i<7 → j<7 → i≠j → sqDist (sites i) (sites j)=r (digit 7 F.sourceWord i j))
    (small : ∀ a i,i<7 → s a i<6)
    (seen : ∀ a i,i<7 → sqDist (sites (7+a.val)) (sites i)=r (s a i))
    (symm : ∀ a b,m a b=m b a)
    (edge : ∀ a b,a≠b → m a b<6 ∧ sqDist (sites (7+a.val)) (sites (7+b.val))=r (m a b))
    (maximum : ∀ i j,i<12 → j<12 → sqDist (sites i) (sites j)≤r 5)
    (attained : ∃ i j,i<12 ∧ j<12 ∧ sqDist (sites i) (sites j)=r 5)
    (cap : ∀ c,c<6 → (pairs.map (fun e=>digit 7 F.sourceWord e.1 e.2) ++
      arrangementLabels (fun i=>vertices.map (s i)) m (List.finRange 5) []).count c≤15) : False := by
  obtain ⟨M,member,box⟩:=ConicFiber.signed_exceptional_original_box C g models cover aligned fine t root
  let X:=fun n=>U n+V n/2
  let Y:=fun n=>Real.sqrt 3*V n/2
  apply original_box_impossible ⟨F.sourceWord,M.fiber.centers⟩ (closed M member)
    sites r s m B bpos X Y (ConicFrame.cartesian_metric sites B U V metric)
    _ positive core small seen symm edge maximum attained cap
  intro n hn
  obtain ⟨xp,yp⟩:=pins n hn
  obtain ⟨xx,yy⟩:=ConicFrame.cartesian_pin (val t C.common) _ _ (U n) (V n) qn xp yp
  have coordinates:=box n hn
  change ObserverInterval.Represents ObserverInterval.stride
    (ObserverInterval.pin (ConicFiber.center M.fiber n)) (U n+V n/2,Real.sqrt 3*V n/2)
  rw [xx,yy]
  exact ⟨ObserverInterval.scaledCenter_rep coordinates.1,ObserverInterval.scaledCenter_rep coordinates.2⟩

end Erdos132.ConicTwelve
#print axioms Erdos132.ConicTwelve.signed_exceptional_original_twelve

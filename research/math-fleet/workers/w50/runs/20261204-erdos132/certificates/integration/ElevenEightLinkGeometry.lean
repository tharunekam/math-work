import ElevenEightRootLinks
import FieldQuotaGeometry

noncomputable section
namespace Erdos132.ElevenEightLinkGeometry
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ElevenEightRootLinks

/-- Three true old edges and six true spokes in one positive squared-distance
scale uniquely determine the true distance between the two new sites. -/
theorem scaled_link (c : Chart) (u v : ℕ) (a b d p z : Plane) {s : ℝ} (hs : 0<s)
    (ab : sqDist a b=s*(core c 0 1:ℝ)) (ad : sqDist a d=s*(core c 0 2:ℝ))
    (bd : sqDist b d=s*(core c 1 2:ℝ))
    (pu : ∀i : Fin 3, sqDist p (![a,b,d] i)=s*(spoke c u i.val:ℝ))
    (zv : ∀i : Fin 3, sqDist z (![a,b,d] i)=s*(spoke c v i.val:ℝ)) :
    (gram c:ℝ)*sqDist p z=s*(link c u v:ℝ) := by
  have x := Erdos132.FieldQuota.gram_difference a b d p z
  dsimp only at x
  have pa := pu 0
  have pb := pu 1
  have pd := pu 2
  have za := zv 0
  have zb := zv 1
  have zd := zv 2
  change sqDist p a=s*(spoke c u 0:ℝ) at pa
  change sqDist p b=s*(spoke c u 1:ℝ) at pb
  change sqDist p d=s*(spoke c u 2:ℝ) at pd
  change sqDist z a=s*(spoke c v 0:ℝ) at za
  change sqDist z b=s*(spoke c v 1:ℝ) at zb
  change sqDist z d=s*(spoke c v 2:ℝ) at zd
  rw [ab,ad,bd,pa,pb,pd,za,zb,zd] at x
  have reduction : s^2*((gram c:ℝ)*sqDist p z-s*(link c u v:ℝ))=0 := by
    dsimp only [gram,link]
    push_cast
    linear_combination x
  exact sub_eq_zero.mp ((mul_eq_zero.mp reduction).resolve_left (pow_ne_zero 2 hs.ne'))

end Erdos132.ElevenEightLinkGeometry
#print axioms Erdos132.ElevenEightLinkGeometry.scaled_link

import DiameterRingIncidence
import PolygonPaletteWitness
import Mathlib.Tactic

namespace Erdos132.DiameterCover
open Erdos132.PlanarGram Erdos132.RingDiameter Erdos132.PolygonPalette

noncomputable def radialDot (c a b : Plane) : ℝ :=
  (a 0-c 0)*(b 0-c 0)+(a 1-c 1)*(b 1-c 1)

theorem dot_distance (c a b : Plane) :
    2*radialDot c a b=sqDist c a+sqDist c b-sqDist a b := by
  simp only [radialDot,sqDist_coords]
  ring

private theorem span_identity (c a b x : Plane) (i : Fin 2) :
    (sqDist c a*sqDist c b-(radialDot c a b)^2)*(x i-c i)=
    (sqDist c b*radialDot c a x-radialDot c a b*radialDot c b x)*(a i-c i)+
    (sqDist c a*radialDot c b x-radialDot c a b*radialDot c a x)*(b i-c i) := by
  fin_cases i <;> simp [radialDot,sqDist_coords] <;> ring

/-- Choose a farthest pair a,b of ordinary unit neighbors. Every third neighbor lies
strictly between their rays, using only comparisons of physical squared distances. -/
theorem between_of_farthest {c a b x : Plane}
    (ra : sqDist c a=1) (rb : sqDist c b=1) (rx : sqDist c x=1)
    (ab : a≠b) (ax : a≠x) (bx : b≠x) (short : sqDist a b≤1)
    (farA : sqDist a x≤sqDist a b) (farB : sqDist b x≤sqDist a b) :
    BetweenRays c a x b := by
  let q := radialDot c a b
  let u := radialDot c a x
  let v := radialDot c b x
  have qab := dot_distance c a b
  have uax := dot_distance c a x
  have vbx := dot_distance c b x
  rw [ra,rb] at qab
  rw [ra,rx] at uax
  rw [rb,rx] at vbx
  have qpos : 0<q := by dsimp [q]; linarith only [short,qab]
  have qlt : q<1 := by dsimp [q]; linarith only [sqDist_pos ab,qab]
  have qu : q≤u := by dsimp [q,u]; linarith only [qab,uax,farA]
  have qv : q≤v := by dsimp [q,v]; linarith only [qab,vbx,farB]
  have ult : u<1 := by dsimp [u]; linarith only [sqDist_pos ax,uax]
  have vlt : v<1 := by dsimp [v]; linarith only [sqDist_pos bx,vbx]
  have den : 0<1-q^2 := by
    have mul := mul_pos (sub_pos.mpr qlt) (show 0<1+q by linarith only [qpos])
    nlinarith only [mul]
  have coeff {s t : ℝ} (hs : q≤s) (ht : t<1) : 0<s-q*t := by
    have positive := mul_pos qpos (sub_pos.mpr ht)
    nlinarith only [positive,hs]
  refine ⟨(u-q*v)/(1-q^2),(v-q*u)/(1-q^2),div_pos (coeff qu vlt) den,
    div_pos (coeff qv ult) den,?_⟩
  intro i
  have span := span_identity c a b x i
  rw [ra,rb] at span
  change (1*1-q^2)*(x i-c i)=(1*u-q*v)*(a i-c i)+(1*v-q*u)*(b i-c i) at span
  field_simp [den.ne']
  nlinarith only [span]

/-- Two ordinary extremes suffice to turn every other ordinary hub neighbor into a
globally pendant vertex; no hypothesis about any further diameter edge is needed. -/
theorem ordinary_pendant {c a b x : Plane} {A : Set Plane}
    (ra : sqDist c a=1) (rb : sqDist c b=1) (rx : sqDist c x=1)
    (ab : a≠b) (ax : a≠x) (bx : b≠x) (short : sqDist a b≤1)
    (farA : sqDist a x≤sqDist a b) (farB : sqDist b x≤sqDist a b)
    (oa : ∀ y∈A, sqDist y a≤1) (ob : ∀ y∈A, sqDist y b≤1) :
    ∀ y∈A, y≠c → sqDist y x<1 := by
  have mid := between_of_farthest ra rb rx ab ax bx short farA farB
  intro y hy yc
  exact unit_or_larger_ring (by norm_num : (1:ℝ)≤1) ab ra rx rb mid yc.symm (oa y hy) (ob y hy)

/-- An active ordinary point may use a mate of any diameter status to expose it
in the ordinary set. This also applies to each successive length rank. -/
theorem active_rank_exposes {S : Set Plane} {x : Plane} {r : ℝ}
    (mate : ∃ y : Plane, sqDist y x=r ∧ ∀ z∈S, sqDist y z≤r) :
    ∃ y : Plane, ∀ z∈S, z≠x → radialProjection y x z<radialProjection y x x := by
  obtain ⟨y,h,inside⟩ := mate
  refine ⟨y,set_projection ?_⟩
  intro z hz
  rw [h]
  exact inside z hz

/-- Residual diameter edges, deleted ordinary pendants, two ordinary extremes per
hub, and the diameter-endpoint degree-two bound give the complete finite estimate. -/
theorem cover_budget {n k f z leaves ordinary between residual total : Nat}
    (afterDeletion : residual+k+leaves+z≤n)
    (extremes : ordinary≤2*k) (endpointDegree : 2*f+between≤2*k)
    (partition : total=residual+leaves+ordinary+between+f) :
    total+z+f≤n+3*k := by omega

/-- The number of shortest edges incident to the two convex sets is the only error
in the lower-bound transfer to the original diameter cover. -/
theorem original_cover {n k f z edges touch : Nat} (rich : n<edges)
    (budget : edges+z+f≤n+3*k) (minimum : n<3*z+touch) :
    n+4+3*f≤9*k+touch := by omega

theorem maximal_matching {n k f touch matching : Nat} (cover : n+4+3*f≤9*k+touch)
    (ends : k≤2*matching) : n+4+3*f≤18*matching+touch := by omega

end Erdos132.DiameterCover

#print axioms Erdos132.DiameterCover.dot_distance
#print axioms Erdos132.DiameterCover.between_of_farthest
#print axioms Erdos132.DiameterCover.ordinary_pendant
#print axioms Erdos132.DiameterCover.active_rank_exposes
#print axioms Erdos132.DiameterCover.cover_budget
#print axioms Erdos132.DiameterCover.original_cover
#print axioms Erdos132.DiameterCover.maximal_matching

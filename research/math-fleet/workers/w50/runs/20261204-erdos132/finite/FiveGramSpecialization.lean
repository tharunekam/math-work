import GramSpecialization

namespace Erdos132.FiveGramSpecialization

open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.GramSpecialization (lifts)

/-- A three-by-three off-principal minor of the doubled, anchored Gram matrix.
Rows correspond to sites 1,2,3 and columns to sites 1,2,4. -/
def minor {K : Type*} [CommRing K] (a b c d ab ac ad bc bd cd : K) : K :=
  let u := a+b-ab
  let v := a+d-ad
  let w := b+d-bd
  let x := c+a-ac
  let y := c+b-bc
  let z := c+d-cd
  (2*a)*((2*b)*z-w*y)-u*(u*z-w*x)+v*(u*y-(2*b)*x)

theorem constant {K : Type*} [CommRing K] (t : K) : minor t t t t t t t t t t = t^3 := by
  unfold minor
  ring

theorem physical (o a b c d : Plane) : minor (sqDist o a) (sqDist o b) (sqDist o c)
    (sqDist o d) (sqDist a b) (sqDist a c) (sqDist a d) (sqDist b c) (sqDist b d) (sqDist c d) = 0 := by
  simp only [minor,PlanarGram.sqDist_coords]
  ring

private theorem map_minor {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (a b c d ab ac ad bc bd cd : R) : f (minor a b c d ab ac ad bc bd cd) =
    minor (f a) (f b) (f c) (f d) (f ab) (f ac) (f ad) (f bc) (f bd) (f cd) := by
  simp [minor]

private theorem homogeneous (s a b c d ab ac ad bc bd cd : ℝ) :
    minor (s*a) (s*b) (s*c) (s*d) (s*ab) (s*ac) (s*ad) (s*bc) (s*bd) (s*cd) =
      s^3*minor a b c d ab ac ad bc bd cd := by unfold minor; ring

/-- Unlike the principal minor, the five-site coefficient is one. Over a
field every nonzero residue is covered, including characteristic two. -/
theorem no_five {R K : Type*} [CommRing R] [CommRing K]
    (realize : R →+* ℝ) (faithful : Function.Injective realize) (test : R →+* K)
    (s : ℝ) (hs : s≠0) (t : K) (survives : t^3≠0) (o a b c d : Plane)
    (oa : lifts realize test s t (sqDist o a)) (ob : lifts realize test s t (sqDist o b))
    (oc : lifts realize test s t (sqDist o c)) (od : lifts realize test s t (sqDist o d))
    (ab : lifts realize test s t (sqDist a b)) (ac : lifts realize test s t (sqDist a c))
    (ad : lifts realize test s t (sqDist a d)) (bc : lifts realize test s t (sqDist b c))
    (bd : lifts realize test s t (sqDist b d)) (cd : lifts realize test s t (sqDist c d)) : False := by
  obtain ⟨i,hi,ti⟩ := oa
  obtain ⟨j,hj,tj⟩ := ob
  obtain ⟨k,hk,tk⟩ := oc
  obtain ⟨l,hl,tl⟩ := od
  obtain ⟨m,hm,tm⟩ := ab
  obtain ⟨n,hn,tn⟩ := ac
  obtain ⟨p,hp,tp⟩ := ad
  obtain ⟨q,hq,tq⟩ := bc
  obtain ⟨r,hr,tr⟩ := bd
  obtain ⟨v,hv,tv⟩ := cd
  have geo := physical o a b c d
  rw [hi,hj,hk,hl,hm,hn,hp,hq,hr,hv,homogeneous] at geo
  have zero := (mul_eq_zero.mp geo).resolve_left (pow_ne_zero _ hs)
  have original : minor i j k l m n p q r v=0 := faithful (by rw [map_minor,map_zero]; exact zero)
  have spec := congrArg test original
  rw [map_minor,map_zero,ti,tj,tk,tl,tm,tn,tp,tq,tr,tv,constant] at spec
  exact survives spec

end Erdos132.FiveGramSpecialization
#print axioms Erdos132.FiveGramSpecialization.constant
#print axioms Erdos132.FiveGramSpecialization.physical
#print axioms Erdos132.FiveGramSpecialization.no_five

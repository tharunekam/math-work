import PhysicalScaleSeparation

namespace Erdos132.FlatScaleComparison
open Erdos132.PlanarGram Erdos132.QuadraticPalettePlane Erdos132.QuadraticPaletteSites
open Erdos132.QuadraticPaletteGraph Erdos132.QuadraticPaletteAlgebra Erdos132.QuadraticPaletteFrames
open Erdos132.ConjugatePalettePlane Erdos132.PhysicalScaleSeparation

universe uI
variable {ι : Type uI} {K : Subfield ℝ} {x : ℝ} (M : Model ι K x)

private theorem weight_dist {a b : ι} (tag : M.colour a b=false) :
    lengthSq M.unit (M.site a) (M.site b)=(M.weight a b:ℝ) := by
  simpa only [tag,Bool.false_eq_true,if_false] using M.realized a b

private theorem flat_formula {a b c : ι} (ab : M.colour a b=false)
    (ac : M.colour a c=false) (bc : M.colour b c=false) (flat : Flat (M.site a) (M.site b) (M.site c)) :
    4*(M.weight a b:ℝ)*(M.weight a c:ℝ)-
      ((M.weight a b:ℝ)+(M.weight a c:ℝ)-(M.weight b c:ℝ))^2=0 := by
  have raw := scaled_heron M.unit (M.site a) (M.site b) (M.site c)
  change area _ _ _=0 at flat
  simpa only [weight_dist M ab,weight_dist M ac,weight_dist M bc,flat,mul_zero,
    zero_pow (by decide : (2:ℕ)≠0)] using raw

private theorem two_rows {x t A B : ℝ} (xt : x≠t) (h : x*A=B) (h' : t*A=B) : A=0 ∧ B=0 := by
  have zero : (x-t)*A=0 := by linear_combination h-h'
  have z := (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr xt)
  exact ⟨z,by simpa only [z,mul_zero] using h.symm⟩

/-- If the three fixed vertices lie on a line, two distinct realizations force
each fourth vertex to have a fixed spoke to at least one endpoint of the
longest side of the fixed triangle. -/
theorem endpoint {y : ℝ} (xy : x≠y) (second : Realizes M y) {a b c : ι}
    (tri : Triangle M.colour false a b c) (flat : Flat (M.site a) (M.site b) (M.site c))
    (left : lengthSq M.unit (M.site a) (M.site c)≤lengthSq M.unit (M.site a) (M.site b))
    (right : lengthSq M.unit (M.site b) (M.site c)≤lengthSq M.unit (M.site a) (M.site b)) :
    PairHits M.colour false a b := by
  obtain ⟨ab,ac,bc,hab,hac,hbc⟩ := tri
  rw [weight_dist M hac,weight_dist M hab] at left
  rw [weight_dist M hbc,weight_dist M hab] at right
  let d : ℝ := M.weight a b
  let e : ℝ := M.weight a c
  let f : ℝ := M.weight b c
  let w := (d+e-f)/(2*d)
  have det := flat_formula M hab hac hbc flat
  intro q
  by_cases aa : a=q
  · exact Or.inl (Or.inl aa)
  by_cases bb : b=q
  · exact Or.inr (Or.inl bb)
  by_cases A : M.colour a q=false
  · exact Or.inl (Or.inr A)
  by_cases B : M.colour b q=false
  · exact Or.inr (Or.inr B)
  have av : M.colour a q=true := by cases v : M.colour a q <;> simp_all
  have bv : M.colour b q=true := by cases v : M.colour b q <;> simp_all
  have variance (t : ℝ) (realized : Realizes M t) :
      0<w ∧ w<1 ∧ (1-w)*(t*(M.weight a q:ℝ))+w*(t*(M.weight b q:ℝ))-
        profile M t c q=w*(1-w)*d := by
    obtain ⟨k,_,g,p⟩ := realized
    have gd := gram k (g a) (g b) (g c) (g q)
    rw [p a b,p a c,p b c,p a q,p b q,p c q] at gd
    have gn : determinant d e f (t*(M.weight a q:ℝ)) (t*(M.weight b q:ℝ)) (profile M t c q)=0 := by
      simpa only [profile,hab,hac,hbc,av,bv,Bool.false_eq_true,if_false,if_true,d,e,f] using gd
    exact flat_variance d e f _ _ _ (M.weight_pos ab) (M.weight_pos ac) (M.weight_pos bc)
      left right det gn
  obtain ⟨wp,wl,rx⟩ := variance x (original M)
  obtain ⟨_,_,ry⟩ := variance y second
  let S := (1-w)*(M.weight a q:ℝ)+w*(M.weight b q:ℝ)
  let C := w*(1-w)*d
  have pp : 0<S := add_pos (mul_pos (sub_pos.mpr wl) (M.weight_pos aa))
    (mul_pos wp (M.weight_pos bb))
  have cp : 0<C := mul_pos (mul_pos wp (sub_pos.mpr wl)) (M.weight_pos ab)
  cases mc : M.colour c q with
  | false =>
    simp only [profile,mc,Bool.false_eq_true,if_false] at rx ry
    have h1 : x*S=C+(M.weight c q:ℝ) := by dsimp only [S,C]; linear_combination rx
    have h2 : y*S=C+(M.weight c q:ℝ) := by dsimp only [S,C]; linear_combination ry
    exact ((ne_of_gt pp) (two_rows xy h1 h2).1).elim
  | true =>
    simp only [profile,mc,if_true] at rx ry
    have h1 : x*(S-(M.weight c q:ℝ))=C := by dsimp only [S,C]; linear_combination rx
    have h2 : y*(S-(M.weight c q:ℝ))=C := by dsimp only [S,C]; linear_combination ry
    exact ((ne_of_gt cp) (two_rows xy h1 h2).2).elim

private theorem projected (k : ℝ) (a b u v : Plane) (fu : Flat a b u) (fv : Flat a b v) :
    4*lengthSq k a b*lengthSq k u v=
      ((lengthSq k a u-lengthSq k b u)-(lengthSq k a v-lengthSq k b v))^2 := by
  have z := Erdos132.LineProjectionSquare.projection (coords a) (coords b) (coords u) (coords v)
  change area (coords a) (coords b) (coords u)=0 at fu
  change area (coords a) (coords b) (coords v)=0 at fv
  simp only [fu,fv,sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at z
  have coord (p q : Plane) : distanceSq (coords p) (coords q)=sqDist p q :=
    (sqDist_coords p q).symm
  simp only [coord] at z
  unfold lengthSq
  linear_combination k^2*z

/-- The missing chord of two flat fixed triangles is determined by their
five shared ranges in every realization. -/
theorem closing {y : ℝ} (xy : x≠y) (second : Realizes M y) {a b u v : ι}
    (ab : a≠b) (uv : u≠v) (hab : M.colour a b=false)
    (au : M.colour a u=false) (bu : M.colour b u=false)
    (av : M.colour a v=false) (bv : M.colour b v=false)
    (fu : Flat (M.site a) (M.site b) (M.site u))
    (fv : Flat (M.site a) (M.site b) (M.site v)) : M.colour u v=false := by
  have known (t : ℝ) (realized : Realizes M t) :
      4*(M.weight a b:ℝ)*profile M t u v=
        (((M.weight a u:ℝ)-(M.weight b u:ℝ))-((M.weight a v:ℝ)-(M.weight b v:ℝ)))^2 := by
    obtain ⟨k,kp,g,row⟩ := realized
    have fixed (i j : ι) (tag : M.colour i j=false) : lengthSq k (g i) (g j)=(M.weight i j:ℝ) := by
      simpa only [profile,tag,Bool.false_eq_true,if_false] using row i j
    have line (w : ι) (aw : M.colour a w=false) (bw : M.colour b w=false)
        (prior : Flat (M.site a) (M.site b) (M.site w)) : Flat (g a) (g b) (g w) := by
      have metric := scaled_heron k (g a) (g b) (g w)
      rw [fixed a b hab,fixed a w aw,fixed b w bw,flat_formula M hab aw bw prior] at metric
      change area _ _ _=0
      by_contra nz
      have pos : 0<4*(k*area (coords (g a)) (coords (g b)) (coords (g w)))^2 :=
        mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero kp.ne' nz))
      exact pos.ne metric
    have z := projected k (g a) (g b) (g u) (g v) (line u au bu fu) (line v av bv fv)
    rwa [fixed a b hab,row u v,fixed a u au,fixed b u bu,fixed a v av,fixed b v bv] at z
  cases tag : M.colour u v with
  | false => rfl
  | true =>
    have a1 := known x (original M)
    have a2 := known y second
    simp only [profile,tag,if_true] at a1 a2
    have prod : (x-y)*(4*(M.weight a b:ℝ)*(M.weight u v:ℝ))=0 := by linear_combination a1-a2
    exact ((mul_ne_zero (sub_ne_zero.mpr xy) (mul_ne_zero
      (mul_ne_zero (by norm_num) (M.weight_pos ab).ne') (M.weight_pos uv).ne')) prod).elim

end Erdos132.FlatScaleComparison
#print axioms Erdos132.FlatScaleComparison.endpoint
#print axioms Erdos132.FlatScaleComparison.closing

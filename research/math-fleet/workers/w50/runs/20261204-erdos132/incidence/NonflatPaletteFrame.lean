import LineProjectionSquare
import QuadraticPaletteConclusion

namespace Erdos132.NonflatPaletteFrame
open Erdos132.QuadraticPaletteAlgebra Erdos132.QuadraticPalettePlane
open Erdos132.QuadraticPaletteField Erdos132.QuadraticPaletteGraph
open Erdos132.QuadraticPaletteSites Erdos132.QuadraticPaletteConclusion
open Erdos132.PlanarGram

universe uI
variable {ι : Type uI} {K : Subfield ℝ} {x : ℝ} (M : Model ι K x)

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

private theorem fixed_of_inside (outside : x∉K) {u v : ι} (uv : u≠v)
    (inside : lengthSq M.unit (M.site u) (M.site v)∈K) : M.colour u v=false := by
  cases h : M.colour u v with
  | false => rfl
  | true =>
    exfalso
    apply outside
    have row := M.realized u v
    simp [h] at row
    have nz : (M.weight u v:ℝ)≠0 := (M.weight_pos uv).ne'
    have eq : x=lengthSq M.unit (M.site u) (M.site v)/(M.weight u v:ℝ) :=
      (eq_div_iff nz).mpr row.symm
    rw [eq]
    exact K.div_mem inside (M.weight u v).property

private theorem missing_fixed (outside : x∉K) {a b u v : ι} (ab : a≠b) (uv : u≠v)
    (hab : M.colour a b=false) (au : M.colour a u=false) (bu : M.colour b u=false)
    (av : M.colour a v=false) (bv : M.colour b v=false)
    (fu : Flat (M.site a) (M.site b) (M.site u)) (fv : Flat (M.site a) (M.site b) (M.site v)) :
    M.colour u v=false := by
  apply fixed_of_inside M outside uv
  have z := projected M.unit (M.site a) (M.site b) (M.site u) (M.site v) fu fv
  rw [M.realized a b,M.realized a u,M.realized b u,M.realized a v,M.realized b v] at z
  simp [hab,au,bu,av,bv] at z
  let n : K := ((M.weight a u-M.weight b u)-(M.weight a v-M.weight b v))^2
  let d : K := 4*M.weight a b
  have dp : 0<(d:ℝ) := by
    simp only [d]
    push_cast
    exact mul_pos (by norm_num) (M.weight_pos ab)
  have eq : lengthSq M.unit (M.site u) (M.site v)=(n:ℝ)/(d:ℝ) := by
    apply (eq_div_iff dp.ne').mpr
    dsimp only [n,d]
    push_cast
    linear_combination z
  rw [eq]
  exact K.div_mem n.property d.property

theorem diamonds_if_flat (positive : 0<x) (outside : x∉K)
    (allflat : ∀ r {a b c : ι}, Triangle M.colour r a b c →
      Flat (M.site a) (M.site b) (M.site c)) : Diamond M.colour := by
  intro r a b u v ab hab au bu av bv
  by_cases uv : u=v
  · exact Or.inl uv
  by_cases a_u : a=u
  · subst u
    exact av
  by_cases b_u : b=u
  · subst u
    exact bv
  by_cases a_v : a=v
  · subst v
    exact Or.inr ((M.symmetry u a).trans (au.resolve_left a_u))
  by_cases b_v : b=v
  · subst v
    exact Or.inr ((M.symmetry u b).trans (bu.resolve_left b_u))
  have eau := au.resolve_left a_u
  have ebu := bu.resolve_left b_u
  have eav := av.resolve_left a_v
  have ebv := bv.resolve_left b_v
  have fu := allflat r (a:=a) (b:=b) (c:=u) ⟨ab,a_u,b_u,hab,eau,ebu⟩
  have fv := allflat r (a:=a) (b:=b) (c:=v) ⟨ab,a_v,b_v,hab,eav,ebv⟩
  apply Or.inr
  cases r with
  | false => exact missing_fixed M outside ab uv hab eau ebu eav ebv fu fv
  | true =>
    have fixed := missing_fixed (M.swap positive) (inv_not_mem outside) ab uv
      (by simp [Model.swap,hab]) (by simp [Model.swap,eau]) (by simp [Model.swap,ebu])
      (by simp [Model.swap,eav]) (by simp [Model.swap,ebv]) fu fv
    simpa [Model.swap] using fixed

/-- A genuinely new squared scale on at least six sites has a nonflat
monochromatic frame in the original Euclidean configuration. -/
theorem exists_frame (positive : 0<x) (outside : x∉K)
    (both : ∀ r, ∃ u v, u≠v ∧ M.colour u v≠r)
    (six : Fin 6 → ι) (inj : Function.Injective six) :
    ∃ r a b c, Triangle M.colour r a b c ∧ ¬Flat (M.site a) (M.site b) (M.site c) := by
  classical
  by_contra no
  have allflat : ∀ r {a b c : ι}, Triangle M.colour r a b c →
      Flat (M.site a) (M.site b) (M.site c) := by
    intro r a b c tri
    by_contra nonflat
    exact no ⟨r,a,b,c,tri,nonflat⟩
  exact impossible_of_six M.colour M.symmetry (endpoints_if_flat M positive outside allflat)
    (diamonds_if_flat M positive outside allflat) both six inj

end Erdos132.NonflatPaletteFrame

#print axioms Erdos132.NonflatPaletteFrame.diamonds_if_flat
#print axioms Erdos132.NonflatPaletteFrame.exists_frame

import FiniteForeignPalette

namespace Erdos132.PositiveForeignPowers
open Erdos132.PlanarGram Erdos132.QuadraticPaletteSites Erdos132.QuadraticPalettePlane
open Erdos132.ConjugatePalettePlane Finset

/-- In a foreign two-colour six-site model the quadratic generator and its
different conjugate are both positive. Its trace and norm are positive, and
none of its nonzero positive powers lies in the ground field. -/
theorem model {ι : Type*} {K : Subfield ℝ} {x : ℝ} (M : Model ι K x)
    (positive : 0<x) (outside : x∉K) (both : ∀r,∃i j,i≠j ∧ M.colour i j≠r)
    (six : Fin 6→ι) (inj : Function.Injective six) :
    (∃a b : K,0<(a:ℝ) ∧ 0<(b:ℝ) ∧ x^2-(a:ℝ)*x+(b:ℝ)=0 ∧ 0<(a:ℝ)-x ∧ (a:ℝ)-x≠x) ∧
    ∀n : ℕ,n≠0→x^n∉K := by
  obtain ⟨a,b,c,nz,eq⟩ := Erdos132.QuadraticPaletteConclusion.quadratic M positive both six inj
  obtain ⟨u,v,monic⟩ := QuadraticRealConjugation.monic outside a b c nz eq
  obtain ⟨J,inc,hx,σ,fixes,distinct⟩ := QuadraticRealConjugation.embedding outside u v monic
  let X : J := ⟨x,hx⟩
  let y := σ X
  let lift (r : K) : J := ⟨(r:ℝ),inc r.property⟩
  have fixed (r : K) : σ (lift r)=(r:ℝ) := fixes r
  have yp : 0<y := (conjugate_realization M inc hx σ fixes positive outside both six inj).1
  have nontrivial : y≠x := distinct
  have rel : X^2=lift v+lift u*X := Subtype.ext monic
  have conjugate : y^2=(v:ℝ)+(u:ℝ)*y := by
    simpa only [map_pow,map_add,map_mul,fixed,y] using congrArg σ rel
  have factors : (y-x)*(y+x-(u:ℝ))=0 := by linear_combination conjugate-monic
  have tr := (mul_eq_zero.mp factors).resolve_left (sub_ne_zero.mpr nontrivial)
  have trace : (u:ℝ)=x+y := by linarith only [tr]
  have norm : (v:ℝ)=-(x*y) := by rw [trace] at monic; nlinarith only [monic]
  constructor
  · refine ⟨u,-v,by rw [trace]; positivity,?_,?_,?_,?_⟩
    · simpa [norm] using mul_pos positive yp
    · push_cast
      linear_combination monic
    · linarith only [tr,yp]
    · intro equal
      exact nontrivial (by linarith only [tr,equal])
  · intro n hn mem
    let r : K := ⟨x^n,mem⟩
    have eq : X^n=lift r := Subtype.ext rfl
    have pow : y^n=x^n := by
      change (σ X)^n=(r:ℝ)
      rw [←map_pow,eq,fixed]
    exact nontrivial ((pow_left_inj₀ yp.le positive.le hn).mp pow)

/-- The bounded-order exclusion on the actual unlabelled finite sites,
with no comparison realization or conjugate embedding as an input. -/
theorem physical (A : Finset Plane) (M : Finset ℝ) (K : Subfield ℝ) (x : ℝ)
    (size : 6≤A.card) (positive : 0<x) (outside : x∉K) (zero : (0:ℝ)∉M)
    (fixed : ∃e∈A.offDiag,dist e.1 e.2∉M) (varies : ∃e∈A.offDiag,dist e.1 e.2∈M)
    (ordinary : ∀e∈A.offDiag,dist e.1 e.2∉M→sqDist e.1 e.2∈K)
    (special : ∀e∈A.offDiag,dist e.1 e.2∈M→sqDist e.1 e.2/x∈K) :
    (∃a b : K,0<(a:ℝ) ∧ 0<(b:ℝ) ∧ x^2-(a:ℝ)*x+(b:ℝ)=0 ∧ 0<(a:ℝ)-x ∧ (a:ℝ)-x≠x) ∧
    ∀n : ℕ,n≠0→x^n∉K := by
  obtain ⟨P,_,_,both,six,inj⟩ := FiniteForeignPalette.model A M K x size positive zero fixed varies ordinary special
  exact model P positive outside both six inj

end Erdos132.PositiveForeignPowers
#print axioms Erdos132.PositiveForeignPowers.model
#print axioms Erdos132.PositiveForeignPowers.physical

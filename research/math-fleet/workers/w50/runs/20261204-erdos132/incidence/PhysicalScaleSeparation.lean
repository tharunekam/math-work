import AnchorScaleSeparation
import PhysicalPaletteRealization

namespace Erdos132.PhysicalScaleSeparation
open Erdos132.PlanarGram Erdos132.QuadraticPalettePlane Erdos132.QuadraticPaletteSites
open Erdos132.QuadraticPaletteGraph Erdos132.HeronFrameAlgebra Erdos132.HeronFrameTransport
open Erdos132.ConjugatePalettePlane Erdos132.AnchorScaleSeparation

universe uI
variable {ι : Type uI} {K : Subfield ℝ} {x : ℝ} (M : Model ι K x)

/-- The same labelled metric template realized with parameter t, in arbitrary
positive units. For positive t all off-diagonal entries remain strictly positive. -/
def Realizes (t : ℝ) : Prop :=
  ∃k : ℝ, 0<k ∧ ∃f : ι→Plane, ∀i j,lengthSq k (f i) (f j)=profile M t i j

theorem original : Realizes M x := ⟨M.unit,M.unit_pos,M.site,M.realized⟩

private theorem equation {t : ℝ} (realized : Realizes M t) (a b c i j : ι) :
    Equation (profile M t) a b c i j := by
  obtain ⟨k,hk,f,row⟩ := realized
  have base : Equation (fun u v : ι => lengthSq k (f u) (f v)) a b c i j :=
    EuclideanHeronFrame.metric_frame k hk (f a) (f b) (f c) (f i) (f j)
  simpa only [Equation,row] using base

private theorem affine (i j : ι) : Affine (fun t => profile M t i j) := by
  cases tag : M.colour i j with
  | false => exact ⟨(M.weight i j:ℝ),0,fun t => by simp [profile,tag]⟩
  | true => exact ⟨0,(M.weight i j:ℝ),fun t => by simp [profile,tag,mul_comm]⟩

/-- A fixed nonflat monochrome triangle and a single opposite-colour edge
certify that any third realization repeats one of two known parameter values. -/
theorem fixed_frame {a b c i j : ι} (triangle : Triangle M.colour false a b c)
    (nf : ¬Flat (M.site a) (M.site b) (M.site c)) (ij : i≠j) (marked : M.colour i j=true)
    {u v z : ℝ} (uv : u≠v) (hu : Realizes M u) (hv : Realizes M v) (hz : Realizes M z) :
    z=u ∨ z=v := by
  obtain ⟨ab,_,_,rab,rac,rbc⟩ := triangle
  have ground (l m : ι) (tag : M.colour l m=false) :
      lengthSq M.unit (M.site l) (M.site m)=(M.weight l m:ℝ) := by
    simpa [tag] using M.realized l m
  have area := scaled_heron M.unit (M.site a) (M.site b) (M.site c)
  rw [ground a b rab,ground a c rac,ground b c rbc] at area
  have nz : Erdos132.QuadraticPaletteAlgebra.area (coords (M.site a)) (coords (M.site b))
      (coords (M.site c))≠0 := nf
  have hp : 0<heron (M.weight a b:ℝ) (M.weight a c:ℝ) (M.weight b c:ℝ) := by
    unfold heron along
    rw [area]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero M.unit_pos.ne' nz))
  exact frame_roots (profile M) (affine M) a b c i j
    (M.weight a b:ℝ) (M.weight a c:ℝ) (M.weight b c:ℝ) (M.weight i j:ℝ)
    (M.weight_pos ab) hp (M.weight_pos ij)
    (fun t => by simp [profile,rab]) (fun t => by simp [profile,rac])
    (fun t => by simp [profile,rbc]) (fun t => by simp [profile,marked]) u v uv
    (equation M hu a b c i j) (equation M hv a b c i j) (equation M hz a b c i j)

private theorem swapped (positive : 0<x) {t : ℝ} (tp : 0<t) (h : Realizes M t) :
    Realizes (M.swap positive) t⁻¹ := by
  obtain ⟨k,hk,f,row⟩ := h
  refine ⟨t⁻¹*k,mul_pos (inv_pos.mpr tp) hk,f,?_⟩
  intro i j
  have scale : lengthSq (t⁻¹*k) (f i) (f j)=t⁻¹*lengthSq k (f i) (f j) := by
    unfold lengthSq
    ring
  rw [scale,row]
  cases col : M.colour i j <;> simp [Model.swap,profile,col,tp.ne']

/-- For at least six sites with a foreign two-class palette, all positive
realization parameters form a set of size at most two. -/
theorem at_most_two (positive : 0<x) (outside : x∉K)
    (both : ∀r,∃i j,i≠j ∧ M.colour i j≠r) (six : Fin 6→ι) (inj : Function.Injective six)
    {u v z : ℝ} (up : 0<u) (vp : 0<v) (zp : 0<z) (uv : u≠v)
    (hu : Realizes M u) (hv : Realizes M v) (hz : Realizes M z) : z=u ∨ z=v := by
  obtain ⟨r,a,b,c,tri,nf⟩ := NonflatPaletteFrame.exists_frame M positive outside both six inj
  obtain ⟨i,j,ij,other⟩ := both r
  cases r with
  | false =>
    have tag : M.colour i j=true := by cases col : M.colour i j <;> simp_all
    exact fixed_frame M tri nf ij tag uv hu hv hz
  | true =>
    obtain ⟨ab,ac,bc,rab,rac,rbc⟩ := tri
    have fixed : Triangle (M.swap positive).colour false a b c :=
      ⟨ab,ac,bc,by simp [Model.swap,rab],by simp [Model.swap,rac],by simp [Model.swap,rbc]⟩
    have opposite : (M.swap positive).colour i j=true := by
      cases col : M.colour i j <;> simp_all [Model.swap]
    have result := fixed_frame (M.swap positive) fixed nf ij opposite
      (fun h => uv (inv_inj.mp h)) (swapped M positive up hu) (swapped M positive vp hv)
      (swapped M positive zp hz)
    exact result.imp inv_inj.mp inv_inj.mp

/-- The second value is an actual positive real field conjugate and is
realized by planar sites. Every realizable positive parameter is one of the
original value and that conjugate. -/
theorem exactly_two (positive : 0<x) (outside : x∉K)
    (both : ∀r,∃i j,i≠j ∧ M.colour i j≠r) (six : Fin 6→ι) (inj : Function.Injective six) :
    ∃(s p : K) (y : ℝ), 0<y ∧ y≠x ∧ x+y=(s:ℝ) ∧ x*y=(p:ℝ) ∧
      ∀t : ℝ,0<t→(Realizes M t ↔ t=x ∨ t=y) := by
  obtain ⟨a,b,c,nz,root⟩ := QuadraticPaletteConclusion.quadratic M positive both six inj
  obtain ⟨u,v,monic⟩ := QuadraticRealConjugation.monic outside a b c nz root
  obtain ⟨J,inc,hx,σ,fixes,distinct⟩ := QuadraticRealConjugation.embedding outside u v monic
  let X : J := ⟨x,hx⟩
  let y := σ X
  let lift (r : K) : J := ⟨(r:ℝ),inc r.property⟩
  have fixed (r : K) : σ (lift r)=(r:ℝ) := fixes r
  have rel : X^2=lift v+lift u*X := Subtype.ext monic
  have conjugate : y^2=(v:ℝ)+(u:ℝ)*y := by
    simpa only [map_pow,map_add,map_mul,fixed,y] using congrArg σ rel
  have nontrivial : y≠x := distinct
  have factors : (y-x)*(y+x-(u:ℝ))=0 := by linear_combination conjugate-monic
  have sum := (mul_eq_zero.mp factors).resolve_left (sub_ne_zero.mpr nontrivial)
  have tr : x+y=(u:ℝ) := by linear_combination sum
  have norm : x*y=(-v:K) := by push_cast; rw [←tr] at monic; nlinarith only [monic]
  obtain ⟨yp,coords,row⟩ := conjugate_realization M inc hx σ fixes positive outside both six inj
  let f (i : ι) : Plane := !₂[(coords i).1,(coords i).2]
  have realized : Realizes M y := by
    refine ⟨1,by norm_num,f,?_⟩
    intro i j
    rw [lengthSq,one_mul,sqDist_coords]
    exact row i j
  refine ⟨u,-v,y,yp,nontrivial,tr,norm,?_⟩
  intro t tp
  constructor
  · exact at_most_two M positive outside both six inj positive yp tp nontrivial.symm (original M) realized
  · rintro (rfl|rfl)
    · exact original M
    · exact realized

end Erdos132.PhysicalScaleSeparation
#print axioms Erdos132.PhysicalScaleSeparation.original
#print axioms Erdos132.PhysicalScaleSeparation.fixed_frame
#print axioms Erdos132.PhysicalScaleSeparation.at_most_two
#print axioms Erdos132.PhysicalScaleSeparation.exactly_two

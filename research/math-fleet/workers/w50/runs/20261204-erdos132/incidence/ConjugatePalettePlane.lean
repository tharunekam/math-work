import NonflatPaletteFrame
import RealHeronChart
import EuclideanHeronFrame

namespace Erdos132.ConjugatePalettePlane
open Erdos132.QuadraticPaletteSites Erdos132.QuadraticPalettePlane Erdos132.QuadraticPaletteGraph
open Erdos132.HeronFrameAlgebra Erdos132.HeronFrameTransport

universe uI
variable {ι : Type uI} {K J : Subfield ℝ} {x : ℝ} (M : Model ι K x)

noncomputable def profile (y : ℝ) (i j : ι) : ℝ :=
  if M.colour i j then y*(M.weight i j:ℝ) else (M.weight i j:ℝ)

def includeWeight (inc : K≤J) (a : K) : J := ⟨(a:ℝ),inc a.property⟩

private noncomputable def labels (inc : K≤J) (hx : x∈J) (i j : ι) : J :=
  if M.colour i j then (⟨x,hx⟩:J)*includeWeight inc (M.weight i j)
  else includeWeight inc (M.weight i j)

/-- The actual two-anchor identity survives arbitrary real embeddings fixing K. -/
theorem conjugate_equation (inc : K≤J) (hx : x∈J) (σ : J →+* ℝ)
    (fixes : ∀ a : K, σ (includeWeight inc a)=(a:ℝ)) (o b c i j : ι) :
    Equation (profile M (σ ⟨x,hx⟩)) o b c i j := by
  have orig (a v : ι) : J.subtype (labels M inc hx a v)=lengthSq M.unit (M.site a) (M.site v) := by
    rw [M.realized]
    cases hz : M.colour a v <;> simp [labels,includeWeight,hz]
  have cast (a v : ι) : σ (labels M inc hx a v)=profile M (σ ⟨x,hx⟩) a v := by
    cases hz : M.colour a v <;> simp [labels,profile,hz,fixes]
  have ordinary : Equation (fun a v => lengthSq M.unit (M.site a) (M.site v)) o b c i j :=
    EuclideanHeronFrame.metric_frame M.unit M.unit_pos (M.site o) (M.site b) (M.site c)
      (M.site i) (M.site j)
  have raw := (map_iff J.subtype (labels M inc hx) o b c i j).1 (by
    simpa only [Equation,orig] using ordinary)
  have result := (map_iff σ (labels M inc hx) o b c i j).2 raw
  simpa only [Equation,cast] using result

private theorem red_chart (inc : K≤J) (hx : x∈J) (σ : J →+* ℝ)
    (fixes : ∀ a : K, σ (includeWeight inc a)=(a:ℝ)) {a b c : ι}
    (tri : Triangle M.colour false a b c) (nf : ¬Flat (M.site a) (M.site b) (M.site c)) :
    ∃ v : ι → Vector ℝ, ∀ i j, squared (v i) (v j)=profile M (σ ⟨x,hx⟩) i j := by
  obtain ⟨ab,ac,bc,hab,hac,hbc⟩ := tri
  have grounded (i j : ι) (fixed : M.colour i j=false) :
      lengthSq M.unit (M.site i) (M.site j)=(M.weight i j:ℝ) := by
    simpa [fixed] using M.realized i j
  have z := scaled_heron M.unit (M.site a) (M.site b) (M.site c)
  rw [grounded a b hab,grounded a c hac,grounded b c hbc] at z
  have nonzero : Erdos132.QuadraticPaletteAlgebra.area (coords (M.site a)) (coords (M.site b))
      (coords (M.site c))≠0 := nf
  have hp : 0<heron (M.weight a b:ℝ) (M.weight a c:ℝ) (M.weight b c:ℝ) := by
    unfold heron along
    rw [z]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero M.unit_pos.ne' nonzero))
  apply RealHeronChart.realize _ a b c
  · simpa [profile,hab] using M.weight_pos ab
  · simpa [profile,hab,hac,hbc] using hp
  · exact conjugate_equation M inc hx σ fixes a b c

private theorem positive_scale {y : ℝ} (nz : y≠0)
    (marked : ∃ u v : ι, u≠v ∧ M.colour u v=true)
    (v : ι → Vector ℝ) (row : ∀ i j, squared (v i) (v j)=profile M y i j) : 0<y := by
  obtain ⟨a,b,ab,hab⟩ := marked
  have h : 0≤squared (v a) (v b) := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [row] at h
  have prod : 0≤y*(M.weight a b:ℝ) := by simpa [profile,hab] using h
  rcases lt_trichotomy y 0 with neg|zero|pos
  · exact False.elim ((not_lt_of_ge prod) (mul_neg_of_neg_of_pos neg (M.weight_pos ab)))
  · exact False.elim (nz zero)
  · exact pos

/-- All real relative conjugates are positive and have an exact Euclidean
coordinate realization with the fixed squared lengths preserved. -/
theorem conjugate_realization (inc : K≤J) (hx : x∈J) (σ : J →+* ℝ)
    (fixes : ∀ a : K, σ (includeWeight inc a)=(a:ℝ))
    (positive : 0<x) (outside : x∉K)
    (both : ∀ r, ∃ u v, u≠v ∧ M.colour u v≠r)
    (six : Fin 6 → ι) (inj : Function.Injective six) :
    0<σ ⟨x,hx⟩ ∧ ∃ v : ι → Vector ℝ, ∀ i j,
      squared (v i) (v j)=profile M (σ ⟨x,hx⟩) i j := by
  let z : J := ⟨x,hx⟩
  let y := σ z
  have nz : y≠0 := by
    intro h
    have hz : z=0 := σ.injective (h.trans (map_zero σ).symm)
    exact positive.ne' (congrArg Subtype.val hz)
  obtain ⟨r,a,b,c,tri,nf⟩ := NonflatPaletteFrame.exists_frame M positive outside both six inj
  cases r with
  | false =>
    obtain ⟨v,row⟩ := red_chart M inc hx σ fixes tri nf
    obtain ⟨i,j,ij,diff⟩ := both false
    have marked : M.colour i j=true := by cases h : M.colour i j <;> simp_all
    exact ⟨positive_scale M nz ⟨i,j,ij,marked⟩ v row,v,row⟩
  | true =>
    obtain ⟨ab,ac,bc,hab,hac,hbc⟩ := tri
    have tri' : Triangle (M.swap positive).colour false a b c :=
      ⟨ab,ac,bc,by simp [Model.swap,hab],by simp [Model.swap,hac],by simp [Model.swap,hbc]⟩
    have inv_mem := J.inv_mem hx
    have inv_eq : σ ⟨x⁻¹,inv_mem⟩=y⁻¹ := by
      change σ (z⁻¹)=(σ z)⁻¹
      simp
    obtain ⟨v,row⟩ := red_chart (M.swap positive) inc inv_mem σ fixes tri' nf
    rw [inv_eq] at row
    obtain ⟨i,j,ij,diff⟩ := both true
    have fixed : M.colour i j=false := by cases h : M.colour i j <;> simp_all
    have mark : (M.swap positive).colour i j=true := by simp [Model.swap,fixed]
    have invpos := positive_scale (M.swap positive) (inv_ne_zero nz) ⟨i,j,ij,mark⟩ v row
    have yp : 0<y := inv_pos.mp invpos
    have mul_profile (i j : ι) : y*profile (M.swap positive) y⁻¹ i j=profile M y i j := by
      cases hc : M.colour i j <;> simp [profile,Model.swap,hc,nz,mul_assoc]
    let t := Real.sqrt y
    have root : t^2=y := Real.sq_sqrt yp.le
    refine ⟨yp,fun i => (t*(v i).1,t*(v i).2),?_⟩
    intro i j
    calc
      _ = t^2*squared (v i) (v j) := by unfold squared; dsimp; ring
      _ = _ := by rw [root,row,mul_profile]

end Erdos132.ConjugatePalettePlane

#print axioms Erdos132.ConjugatePalettePlane.conjugate_equation
#print axioms Erdos132.ConjugatePalettePlane.conjugate_realization

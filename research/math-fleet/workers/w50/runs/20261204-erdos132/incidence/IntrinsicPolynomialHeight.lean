import RationalQuadraticHeight
import IntrinsicGramAnchors

namespace Erdos132.IntrinsicPolynomialHeight

open Finset
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.IntrinsicGramAnchors (discriminant)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- A property of the distance table alone. The three squared side lengths
of one nondegenerate anchor triangle give a positive Gram discriminant in
the fixed rational square class c. All measured squared lengths use the
same integral normalization. -/
def ModelAtHeight (A : Finset Plane) (c H : ℕ) : Prop :=
  ∃ (s : ℝ) (label : ℝ → ℤ), 0<s ∧
    (∀ x∈A, ∀ y∈A, s*(label (dist x y):ℝ)=sqDist x y) ∧
    (∀ d∈rareDistances A, 0<label d ∧ label d≤(H:ℤ)) ∧
    ∃ o∈A, ∃ u∈A, ∃ v∈A, u≠o ∧ ∃ t : ℚ, t≠0 ∧
      discriminant (label (dist u o)) (label (dist v o)) (label (dist u v))=(c:ℚ)*t^2

abbrev Model (A : Finset Plane) (c D : ℕ) : Prop := ModelAtHeight A c (A.card^D)

theorem rational_model_at_height (A : Finset Plane) (c H : ℕ) (hc : 0<c) (model : ModelAtHeight A c H) :
    ∃ (f : Plane → RationalNormFrame.Point) (t : ℚ) (label : ℝ → ℤ),
      (∀ x∈A, ∀ y∈A, (label (dist x y):ℚ)=t*RationalNormFrame.norm c (f x) (f y)) ∧
      ∀ d∈rareDistances A, 0<label d ∧ label d≤(H:ℤ) := by
  obtain ⟨s,label,positive,table,height,o,ho,u,hu,v,hv,distinct,t,tn,disc⟩ := model
  let q (x y : Plane) : ℚ := label (dist x y)
  let g := discriminant (q u o) (q v o) (q u v)
  have shape : g=(c:ℚ)*t^2 := disc
  have gr : 0<g := by rw [shape]; positivity
  have table' (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) :
      s*(q x y:ℝ)=sqDist x y := by simpa [q] using table x hx y hy
  have side_real : 0<(q u o:ℝ) := by
    apply pos_of_mul_pos_right _ positive.le
    rw [table' u hu o ho]
    exact Erdos132.PlanarGram.sqDist_pos distinct
  have side : 0<q u o := by exact_mod_cast side_real
  obtain ⟨f,raw⟩ := IntrinsicGramAnchors.table_model A o u v ho hu hv s positive q table'
  let sites (x : Plane) : RationalNormFrame.Point := ((f x).1,t*(f x).2)
  let factor := 4*(q u o)*g
  have fnz : factor≠0 := ne_of_gt (by dsimp [factor]; positivity)
  refine ⟨sites,1/factor,label,?_,height⟩
  intro x hx y hy
  have co := raw x hx y hy
  change (((f x).1:ℝ)-(f y).1)^2+(g:ℝ)*(((f x).2:ℝ)-(f y).2)^2=
    (4*(q u o:ℝ)*(g:ℝ)/s)*(dist x y)^2 at co
  have length := table' x hx y hy
  change s*(q x y:ℝ)=(dist x y)^2 at length
  rw [←length] at co
  have normalized : (((f x).1:ℝ)-(f y).1)^2+(g:ℝ)*(((f x).2:ℝ)-(f y).2)^2=
      (factor:ℝ)*(q x y:ℝ) := by
    rw [co]
    dsimp [factor]
    push_cast
    field_simp [positive.ne'] <;> ring
  have rat : ((f x).1-(f y).1)^2+g*((f x).2-(f y).2)^2=factor*q x y := by
    exact_mod_cast normalized
  change q x y=1/factor*(((f x).1-(f y).1)^2+(c:ℚ)*(t*(f x).2-t*(f y).2)^2)
  field_simp [fnz]
  rw [shape] at rat
  linear_combination -rat

theorem rational_model (A : Finset Plane) (c D : ℕ) (hc : 0<c) (model : Model A c D) :
    ∃ (f : Plane → RationalNormFrame.Point) (t : ℚ) (label : ℝ → ℤ),
      (∀ x∈A, ∀ y∈A, (label (dist x y):ℚ)=t*RationalNormFrame.norm c (f x) (f y)) ∧
      ∀ d∈rareDistances A, 0<label d ∧ label d≤(A.card^D:ℕ) :=
  rational_model_at_height A c (A.card^D) hc model

theorem eventually_many (c : ℕ) (hc : 0<c) (D m : ℕ) :
    ∃ N : ℕ, ∀ A : Finset Plane, N≤A.card → Model A c D → m≤(rareDistances A).card := by
  obtain ⟨N,applyN⟩ := RationalQuadraticHeight.eventually_many c hc D m
  refine ⟨N,?_⟩
  intro A large model
  obtain ⟨f,t,label,realization,height⟩ := rational_model A c D hc model
  exact applyN A large f t label realization height

/-- A finite family of anchor-area square classes has a common threshold. -/
theorem finite_squareclasses (C : Finset ℕ) (positive : ∀ c∈C,0<c) (D m : ℕ) :
    ∃ N : ℕ, ∀ A : Finset Plane, N≤A.card →
      (∃ c∈C,Model A c D) → m≤(rareDistances A).card := by
  classical
  let threshold (c : ℕ) := if h : c∈C then (eventually_many c (positive c h) D m).choose else 0
  refine ⟨C.sup threshold,?_⟩
  intro A large witness
  obtain ⟨c,hc,model⟩ := witness
  have bound := (Finset.le_sup (f:=threshold) hc).trans large
  simp only [threshold,dif_pos hc] at bound
  exact (eventually_many c (positive c hc) D m).choose_spec A bound model

end Erdos132.IntrinsicPolynomialHeight

#print axioms Erdos132.IntrinsicPolynomialHeight.eventually_many
#print axioms Erdos132.IntrinsicPolynomialHeight.finite_squareclasses
#print axioms Erdos132.IntrinsicPolynomialHeight.rational_model

#print axioms Erdos132.IntrinsicPolynomialHeight.rational_model_at_height

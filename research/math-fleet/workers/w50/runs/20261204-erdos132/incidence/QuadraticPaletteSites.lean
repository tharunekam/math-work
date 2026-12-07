import QuadraticPalettePlane

namespace Erdos132.QuadraticPaletteSites
open Erdos132.PlanarGram Erdos132.QuadraticPalettePlane Erdos132.QuadraticPaletteField
open Erdos132.QuadraticPaletteFrames

/-- A labelled finite or infinite subset of the plane with two length scales.
The global factor permits changing units while exchanging the two colours. -/
structure Model (ι : Type*) (K : Subfield ℝ) (x : ℝ) where
  site : ι → Plane
  injective : Function.Injective site
  unit : ℝ
  unit_pos : 0<unit
  colour : ι → ι → Bool
  symmetry : ∀ i j, colour i j=colour j i
  weight : ι → ι → K
  weight_pos : ∀ {i j}, i≠j → 0<(weight i j:ℝ)
  realized : ∀ i j, lengthSq unit (site i) (site j)=
    if colour i j then x*(weight i j:ℝ) else (weight i j:ℝ)

namespace Model
variable {ι : Type*} {K : Subfield ℝ} {x : ℝ} (M : Model ι K x)

noncomputable def coefficients (i j : ι) : K × K :=
  if M.colour i j then (0,M.weight i j) else (M.weight i j,0)

theorem represented (i j : ι) :
    lengthSq M.unit (M.site i) (M.site j)=value x (M.coefficients i j) := by
  rw [M.realized]
  cases hc : M.colour i j <;> simp [coefficients,value,hc]

noncomputable def swap (positive : 0<x) : Model ι K x⁻¹ where
  site := M.site
  injective := M.injective
  unit := x⁻¹*M.unit
  unit_pos := mul_pos (inv_pos.mpr positive) M.unit_pos
  colour i j := !(M.colour i j)
  symmetry i j := congrArg Bool.not (M.symmetry i j)
  weight := M.weight
  weight_pos := M.weight_pos
  realized i j := by
    have old := M.realized i j
    have step : lengthSq (x⁻¹*M.unit) (M.site i) (M.site j)=
        x⁻¹*lengthSq M.unit (M.site i) (M.site j) := by unfold lengthSq; ring
    rw [step,old]
    cases hc : M.colour i j <;> simp [positive.ne']

private theorem fixed_of_slope {i j : ι} (ne : i≠j) (zero : ((M.coefficients i j).2:ℝ)=0) :
    M.colour i j=false := by
  cases hc : M.colour i j with
  | false => rfl
  | true =>
    have hz : (M.weight i j:ℝ)=0 := by simpa [coefficients,hc] using zero
    exact False.elim ((M.weight_pos ne).ne' hz)

/-- Every nonzero spoke of a fixed nonflat triangle is fixed. -/
theorem fixed_triangle (free : Independent K x) {a b c : ι} (ab : a≠b)
    (nonflat : ¬Flat (M.site a) (M.site b) (M.site c))
    (rab : M.colour a b=false) (rac : M.colour a c=false) (rbc : M.colour b c=false)
    (y : ι) :
    (a≠y → M.colour a y=false) ∧ (b≠y → M.colour b y=false) ∧
      (c≠y → M.colour c y=false) := by
  have d := M.realized a b
  have e := M.realized a c
  have f := M.realized b c
  simp [rab] at d
  simp [rac] at e
  simp [rbc] at f
  obtain ⟨sa,sb,sc⟩ := nonflat_spokes free M.unit_pos (fun h => ab (M.injective h))
    nonflat (M.weight a b) (M.weight a c) (M.weight b c) (M.coefficients a y)
    (M.coefficients b y) (M.coefficients c y) d e f (M.represented a y) (M.represented b y)
    (M.represented c y)
  exact ⟨fun ne => M.fixed_of_slope ne sa,fun ne => M.fixed_of_slope ne sb,
    fun ne => M.fixed_of_slope ne sc⟩

private theorem distinct_of_nonflat {a b c : ι}
    (h : ¬Flat (M.site a) (M.site b) (M.site c)) : a≠b ∧ a≠c ∧ b≠c := by
  constructor
  · intro same
    subst b
    apply h
    simp [Flat,Erdos132.QuadraticPaletteAlgebra.area]
  constructor
  · intro same
    subst c
    apply h
    simp [Flat,Erdos132.QuadraticPaletteAlgebra.area]
  · intro same
    subst c
    apply h
    unfold Flat Erdos132.QuadraticPaletteAlgebra.area
    ring

/-- Once some edge varies, every triangle of fixed edges is flat. -/
theorem fixed_flat (free : Independent K x) {u v : ι} (uv : u≠v) (varies : M.colour u v=true)
    {a b c : ι} (rab : M.colour a b=false) (rac : M.colour a c=false)
    (rbc : M.colour b c=false) : Flat (M.site a) (M.site b) (M.site c) := by
  by_contra nonflat
  have abc := M.distinct_of_nonflat nonflat
  obtain ⟨au,bu,cu⟩ := M.fixed_triangle free abc.1 nonflat rab rac rbc u
  have finish (fixed : M.colour u v=false) : False := by simp [fixed] at varies
  rcases nonflat_spread nonflat (M.site u) with h | h | h
  · have n := M.distinct_of_nonflat h
    exact finish ((M.fixed_triangle free n.1 h rab (au n.2.1) (bu n.2.2) v).2.2 uv)
  · have n := M.distinct_of_nonflat h
    exact finish ((M.fixed_triangle free n.1 h rac (au n.2.1) (cu n.2.2) v).2.2 uv)
  · have n := M.distinct_of_nonflat h
    exact finish ((M.fixed_triangle free n.1 h rbc (bu n.2.1) (cu n.2.2) v).2.2 uv)

/-- Every monochromatic triangle in a genuine two-colour model is flat. -/
theorem monochrome_flat (positive : 0<x) (free : Independent K x) (r : Bool)
    {u v : ι} (uv : u≠v) (opposite : M.colour u v≠r)
    {a b c : ι} (ab : M.colour a b=r) (ac : M.colour a c=r) (bc : M.colour b c=r) :
    Flat (M.site a) (M.site b) (M.site c) := by
  cases r with
  | false =>
    have blue : M.colour u v=true := by cases h : M.colour u v <;> simp_all
    exact M.fixed_flat free uv blue ab ac bc
  | true =>
    have red : M.colour u v=false := by cases h : M.colour u v <;> simp_all
    exact (M.swap positive).fixed_flat (reciprocal free positive.ne') uv
      (by simp [swap,red]) (by simp [swap,ab]) (by simp [swap,ac]) (by simp [swap,bc])

end Model
end Erdos132.QuadraticPaletteSites

#print axioms Erdos132.QuadraticPaletteSites.Model.represented
#print axioms Erdos132.QuadraticPaletteSites.Model.swap
#print axioms Erdos132.QuadraticPaletteSites.Model.fixed_triangle

#print axioms Erdos132.QuadraticPaletteSites.Model.fixed_flat

#print axioms Erdos132.QuadraticPaletteSites.Model.monochrome_flat

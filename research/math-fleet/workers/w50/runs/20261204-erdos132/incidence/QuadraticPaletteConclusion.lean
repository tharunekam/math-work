import QuadraticPaletteLines
import QuadraticPaletteGraph
import SixQuadraticPalette

namespace Erdos132.QuadraticPaletteConclusion
open Erdos132.QuadraticPaletteField Erdos132.QuadraticPalettePlane
open Erdos132.QuadraticPaletteSites Erdos132.QuadraticPaletteGraph
open Erdos132.QuadraticPaletteLines Erdos132.SixQuadraticPalette

universe uI
variable {ι : Type uI} {K : Subfield ℝ} {x : ℝ} (M : Model ι K x)

private theorem different_true {b : Bool} (h : b≠false) : b=true := by cases b <;> simp_all
private theorem different_false {b : Bool} (h : b≠true) : b=false := by cases b <;> simp_all

theorem diamonds (positive : 0<x) (free : Independent K x)
    (both : ∀ r, ∃ u v, u≠v ∧ M.colour u v≠r) : Diamond M.colour := by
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
  obtain ⟨j,k,jk,other⟩ := both r
  have eau := au.resolve_left a_u
  have ebu := bu.resolve_left b_u
  have eav := av.resolve_left a_v
  have ebv := bv.resolve_left b_v
  have fu := M.monochrome_flat positive free r jk other hab eau ebu
  have fv := M.monochrome_flat positive free r jk other hab eav ebv
  have common := line_closed (fun h => ab (M.injective h)) fu fv
  have colours := flat_monochrome M free a_u a_v uv common
  exact Or.inr (colours.2.symm.trans eau)

private noncomputable def sdist (i j : ι) := lengthSq M.unit (M.site i) (M.site j)

private theorem dist_sym (i j : ι) : sdist M i j=sdist M j i := by
  simp only [sdist,lengthSq,Erdos132.PlanarGram.sqDist,dist_comm (M.site i) (M.site j)]

private theorem swap_dist (positive : 0<x) (i j : ι) :
    sdist (M.swap positive) i j=x⁻¹*sdist M i j := by
  change (x⁻¹*M.unit)*Erdos132.PlanarGram.sqDist (M.site i) (M.site j)=
    x⁻¹*(M.unit*Erdos132.PlanarGram.sqDist (M.site i) (M.site j))
  ring

/-- At each exterior site a monochromatic longest triangle side has a
same-colour spoke to at least one of its endpoints. -/
theorem longest_hits_of_flat (positive : 0<x) (lin : LinearAt K x) (invlin : LinearAt K x⁻¹) (r : Bool) {a b c : ι}
    (tri : Triangle M.colour r a b c) (flat : Flat (M.site a) (M.site b) (M.site c))
    (left : sdist M a c≤sdist M a b)
    (right : sdist M b c≤sdist M a b) : PairHits M.colour r a b := by
  obtain ⟨ab,ac,bc,hab,hac,hbc⟩ := tri
  intro y
  by_cases ay : a=y
  · exact Or.inl (Or.inl ay)
  by_cases by' : b=y
  · exact Or.inr (Or.inl by')
  by_cases ea : M.colour a y=r
  · exact Or.inl (Or.inr ea)
  by_cases eb : M.colour b y=r
  · exact Or.inr (Or.inr eb)
  exfalso
  cases r with
  | false =>
    exact fixed_line_spokes_linear M lin ab ac bc flat hab hac hbc left right y ay by'
      (different_true ea) (different_true eb)
  | true =>
    have left' : sdist (M.swap positive) a c≤sdist (M.swap positive) a b := by
      rw [swap_dist,swap_dist]
      exact mul_le_mul_of_nonneg_left left (inv_nonneg.mpr positive.le)
    have right' : sdist (M.swap positive) b c≤sdist (M.swap positive) a b := by
      rw [swap_dist,swap_dist]
      exact mul_le_mul_of_nonneg_left right (inv_nonneg.mpr positive.le)
    exact fixed_line_spokes_linear (M.swap positive) invlin ab ac bc flat
      (by simp [Model.swap,hab]) (by simp [Model.swap,hac]) (by simp [Model.swap,hbc])
      left' right' y ay by' (by simp [Model.swap,different_false ea])
      (by simp [Model.swap,different_false eb])

theorem longest_hits (positive : 0<x) (free : Independent K x) (r : Bool)
    (both : ∀ r, ∃ u v, u≠v ∧ M.colour u v≠r) {a b c : ι}
    (tri : Triangle M.colour r a b c) (left : sdist M a c≤sdist M a b)
    (right : sdist M b c≤sdist M a b) : PairHits M.colour r a b := by
  obtain ⟨i,j,ij,other⟩ := both r
  obtain ⟨ab,ac,bc,hab,hac,hbc⟩ := tri
  have flat := M.monochrome_flat positive free r ij other hab hac hbc
  exact longest_hits_of_flat M positive (linear free) (linear (reciprocal free positive.ne')) r
    ⟨ab,ac,bc,hab,hac,hbc⟩ flat left right

theorem endpoints_of_longest
    (specific : ∀ (r : Bool) {a b c : ι}, Triangle M.colour r a b c →
      sdist M a c≤sdist M a b → sdist M b c≤sdist M a b → PairHits M.colour r a b) :
    Ends M.colour := by
  intro r a b c tri
  obtain ⟨ab,ac,bc,hab,hac,hbc⟩ := tri
  by_cases a1 : sdist M a c≤sdist M a b
  · by_cases a2 : sdist M b c≤sdist M a b
    · exact Or.inl (specific r ⟨ab,ac,bc,hab,hac,hbc⟩ a1 a2)
    · have ab_bc := (lt_of_not_ge a2).le
      exact Or.inr (Or.inr (specific r
        ⟨bc,Ne.symm ab,Ne.symm ac,hbc,(M.symmetry _ _).trans hab,(M.symmetry _ _).trans hac⟩
        (by rwa [dist_sym M b a]) (by rw [dist_sym M c a]; exact a1.trans ab_bc)))
  · have ab_ac := (lt_of_not_ge a1).le
    by_cases a2 : sdist M b c≤sdist M a c
    · exact Or.inr (Or.inl (specific r
        ⟨ac,ab,Ne.symm bc,hac,hab,(M.symmetry _ _).trans hbc⟩
        ab_ac (by rwa [dist_sym M c b])))
    · have ac_bc := (lt_of_not_ge a2).le
      exact Or.inr (Or.inr (specific r
        ⟨bc,Ne.symm ab,Ne.symm ac,hbc,(M.symmetry _ _).trans hab,(M.symmetry _ _).trans hac⟩
        (by rw [dist_sym M b a]; exact ab_ac.trans ac_bc)
        (by rwa [dist_sym M c a])))

theorem endpoints (positive : 0<x) (free : Independent K x)
    (both : ∀ r, ∃ u v, u≠v ∧ M.colour u v≠r) : Ends M.colour :=
  endpoints_of_longest M (fun r t a b => longest_hits M positive free r both t a b)

/-- Without a same-colour nonflat triangle, mere nonmembership in the fixed field
gives the endpoint coverage required by the finite graph obstruction. -/
theorem endpoints_if_flat (positive : 0<x) (outside : x∉K)
    (allflat : ∀ r {a b c : ι}, Triangle M.colour r a b c →
      Flat (M.site a) (M.site b) (M.site c)) : Ends M.colour :=
  endpoints_of_longest M (fun r {a b c} t left right =>
    longest_hits_of_flat M positive (linear_of_not_mem outside)
      (linear_of_not_mem (inv_not_mem outside)) r t (allflat r t) left right)


/-- A real planar model of at least six sites cannot have a freely
varying ratio between two nonempty squared-distance classes. -/
theorem quadratic (positive : 0<x)
    (both : ∀ r, ∃ u v, u≠v ∧ M.colour u v≠r)
    (six : Fin 6 → ι) (inj : Function.Injective six) : Quadratic K x := by
  apply quadratic_of_not_independent
  intro free
  exact impossible_of_six M.colour M.symmetry (endpoints M positive free both)
    (diamonds M positive free both) both six inj

end Erdos132.QuadraticPaletteConclusion

#print axioms Erdos132.QuadraticPaletteConclusion.diamonds
#print axioms Erdos132.QuadraticPaletteConclusion.longest_hits
#print axioms Erdos132.QuadraticPaletteConclusion.endpoints
#print axioms Erdos132.QuadraticPaletteConclusion.quadratic

#print axioms Erdos132.QuadraticPaletteConclusion.longest_hits_of_flat
#print axioms Erdos132.QuadraticPaletteConclusion.endpoints_if_flat

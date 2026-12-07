import QuadraticPaletteSites
import SixTerminalColours

namespace Erdos132.SixQuadraticPalette
open Erdos132.QuadraticPaletteField Erdos132.QuadraticPalettePlane
open Erdos132.QuadraticPaletteSites Erdos132.SixTerminalColours

/-- An explicit nontrivial polynomial over the coefficient field of degree at most two. -/
def Quadratic (K : Subfield ℝ) (x : ℝ) : Prop :=
  ∃ a b c : K, ((a:ℝ)≠0 ∨ (b:ℝ)≠0 ∨ (c:ℝ)≠0) ∧
    (a:ℝ)*x^2+(b:ℝ)*x+(c:ℝ)=0

theorem quadratic_of_not_independent {K : Subfield ℝ} {x : ℝ}
    (h : ¬Independent K x) : Quadratic K x := by
  classical
  by_contra no
  apply h
  intro a b c eq
  by_cases ha : (a:ℝ)=0
  · by_cases hb : (b:ℝ)=0
    · by_cases hc : (c:ℝ)=0
      · exact ⟨ha,hb,hc⟩
      · exact False.elim (no ⟨a,b,c,Or.inr (Or.inr hc),eq⟩)
    · exact False.elim (no ⟨a,b,c,Or.inr (Or.inl hb),eq⟩)
  · exact False.elim (no ⟨a,b,c,Or.inl ha,eq⟩)

/-- Physical two-scale sets containing six sites in general position already force
a quadratic relation. Other sites are unrestricted and the two colours need only
occur somewhere in the original model. -/
theorem of_six_general_position {ι : Type*} {K : Subfield ℝ} {x : ℝ}
    (M : Model ι K x) (positive : 0<x)
    (both : ∀ r : Bool, ∃ u v, u≠v ∧ M.colour u v≠r)
    (six : Fin 6 → ι)
    (position : ∀ a b c, a≠b → a≠c → b≠c →
      ¬Flat (M.site (six a)) (M.site (six b)) (M.site (six c))) : Quadratic K x := by
  apply quadratic_of_not_independent
  intro free
  let e : Colouring := fun i j => M.colour (six i) (six j)
  obtain ⟨r,a,b,c,ab,ac,bc,hab,hac,hbc⟩ := ramsey e
  obtain ⟨u,v,uv,other⟩ := both r
  exact position a b c ab ac bc (M.monochrome_flat positive free r uv other hab hac hbc)

/-- Transfer for arrangements with collinearities. Its two remaining inputs have
the local spoke statements needed from a flat triangle and its middle point. -/
theorem of_local_spokes {ι : Type*} {K : Subfield ℝ} {x : ℝ}
    (M : Model ι K x) (six : Fin 6 → ι)
    (dom : Independent K x → Dominates (fun i j => M.colour (six i) (six j)))
    (middle : Independent K x → HasMiddle (fun i j => M.colour (six i) (six j))) :
    Quadratic K x := by
  apply quadratic_of_not_independent
  intro free
  exact impossible _ (fun i j => M.symmetry (six i) (six j)) (dom free) (middle free)

end Erdos132.SixQuadraticPalette

#print axioms Erdos132.SixQuadraticPalette.quadratic_of_not_independent
#print axioms Erdos132.SixQuadraticPalette.of_six_general_position
#print axioms Erdos132.SixQuadraticPalette.of_local_spokes

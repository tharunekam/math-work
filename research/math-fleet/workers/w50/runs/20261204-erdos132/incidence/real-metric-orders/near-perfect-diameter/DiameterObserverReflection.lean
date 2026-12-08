import DihedralSpokes
import CyclicChordRecurrence
import NearPerfectGeometry

noncomputable section
namespace Erdos132.DiameterObserverReflection
open Finset
open scoped Classical ComplexConjugate
open Erdos132.OrderedChordMismatch (Cadence)

def mirror (w z : ℂ) : ℂ := (w/conj w)*conj z

/-- On the unit circle the second point in an observer fiber is its reflection
    across the line through zero and the observer. -/
theorem mirror_mate {w u v : ℂ} (wn : w≠0) (un : ‖u‖=1) (vn : ‖v‖=1)
    (different : v≠u) (same : dist v w=dist u w) : v=mirror w u := by
  have radial : ‖v/w‖=‖u/w‖ := by rw [norm_div,norm_div,un,vn]
  have unit_distance (a : ℂ) : dist (a/w) 1=dist a w/‖w‖ := calc
    _ = dist (a/w) (w/w) := by rw [div_self wn]
    _ = _ := by simp only [dist_eq_norm,← sub_div,norm_div]
  have spoke : dist (v/w) 1=dist (u/w) 1 := by rw [unit_distance,unit_distance,same]
  have distinct : v/w ≠ u/w := by
    intro eq
    exact different (calc
      v = (v/w)*w := (div_mul_cancel₀ _ wn).symm
      _ = (u/w)*w := by rw [eq]
      _ = u := div_mul_cancel₀ _ wn)
  have reflected := (Erdos132.DihedralSpokes.two_centres (v/w) (u/w) radial spoke).resolve_left distinct
  rw [map_div₀] at reflected
  calc
    v = (v/w)*w := (div_mul_cancel₀ _ wn).symm
    _ = (conj u/conj w)*w := by rw [reflected]
    _ = mirror w u := by unfold mirror; ring

theorem normalized_fiber_le_two (T : Finset ℂ) {w : ℂ} (wn : w≠0)
    (circle : ∀ z∈T, ‖z‖=1) (d : ℝ) :
    (T.filter (fun z => dist z w^2=d)).card≤2 := by
  classical
  let F := T.filter (fun z => dist z w^2=d)
  change F.card≤2
  by_cases has : F.Nonempty
  · obtain ⟨u,hu⟩ := has
    have uh := Finset.mem_filter.mp hu
    have subset : F⊆{u,mirror w u} := by
      intro v hv
      have vh := Finset.mem_filter.mp hv
      by_cases eq : v=u
      · exact Finset.mem_insert.mpr (Or.inl eq)
      have squared := vh.2.trans uh.2.symm
      have same : dist v w=dist u w := by
        simpa only [Real.sqrt_sq (show 0≤dist v w from dist_nonneg),Real.sqrt_sq
          (show 0≤dist u w from dist_nonneg)] using congrArg Real.sqrt squared
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (mirror_mate wn (circle u uh.1) (circle v vh.1) eq same)))
    exact (Finset.card_le_card subset).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp has]
    decide

/-- The reflection axis preserves the actual observed point set and fixes none
    of its points when 2m unit-circle sites use m observer hues. If those sites
    are Nth roots, its phase w/conj w is itself an Nth root. -/
theorem saturated_root_reflection (T : Finset ℂ) (B : Finset ℝ) {w : ℂ} {N : ℕ} (wn : w≠0)
    (present : T.Nonempty) (size : T.card=2*B.card) (circle : ∀ z∈T, ‖z‖=1)
    (roots : ∀ z∈T, z^N=1) (allowed : ∀ z∈T, dist z w^2∈B) :
    (w/conj w)^N=1 ∧ ∀ u∈T, mirror w u∈T ∧ mirror w u≠u := by
  classical
  have fiber := Erdos132.NearPerfectGeometry.saturated_fibers T B (fun z => dist z w^2) allowed size
    (fun d _ => normalized_fiber_le_two T wn circle d)
  have mates (u : ℂ) (hu : u∈T) : mirror w u∈T ∧ mirror w u≠u := by
    let F := T.filter (fun z => dist z w^2=dist u w^2)
    have two : F.card=2 := fiber _ (allowed u hu)
    have other : ∃ v∈F, v≠u := by
      by_contra! all
      have sub : F⊆{u} := fun v hv => Finset.mem_singleton.mpr (all v hv)
      have low := Finset.card_le_card sub
      simp only [Finset.card_singleton] at low
      omega
    obtain ⟨v,hv,ne⟩ := other
    obtain ⟨vt,squared⟩ := Finset.mem_filter.mp hv
    have same : dist v w=dist u w := by
      simpa only [Real.sqrt_sq (show 0≤dist v w from dist_nonneg),Real.sqrt_sq
        (show 0≤dist u w from dist_nonneg)] using congrArg Real.sqrt squared
    have reflected := mirror_mate wn (circle u hu) (circle v vt) ne same
    exact ⟨reflected ▸ vt,fun eq => ne (reflected.trans eq)⟩
  obtain ⟨u,hu⟩ := present
  have r := roots _ (mates u hu).1
  unfold mirror at r
  refine ⟨?_,mates⟩
  simpa only [mul_pow,← map_pow,roots u hu,map_one,mul_one] using r

/-- A single extra sorted spoke hue cannot accommodate a different circle
    radius once the old short chord list has at least five members. -/
theorem radius_of_one_extra (G B : Finset ℝ) (h : ℝ) (w : ℂ) (large : 5≤G.card)
    (sub : G⊆B) (few : B.card≤G.card+1) (pitch : h≠1)
    (old : Cadence h 2 G.sort) (spokes : Cadence h (1+‖w‖^2) B.sort) : ‖w‖=1 := by
  classical
  by_contra ne
  have center : (2:ℝ)≠1+‖w‖^2 := by
    intro eq
    have sq : ‖w‖^2=(1:ℝ)^2 := by linarith
    apply ne
    simpa only [Real.sqrt_sq (norm_nonneg w),Real.sqrt_sq (show (0:ℝ)≤1 by norm_num)] using congrArg Real.sqrt sq
  have fail := Erdos132.CyclicChordRecurrence.finset_mismatch G B old spokes pitch center
  have empty : G\B=∅ := Finset.sdiff_eq_empty_iff_subset.mpr sub
  rw [empty,Finset.empty_union,Finset.card_sdiff_of_subset sub] at fail
  have ordered := Finset.card_le_card sub
  omega

/-- At the radius of a regular polygon, one actual spoke equal to an old
    chord already puts the observer in the same root-of-unity polygon. -/
theorem root_of_old_chord {N : ℕ} {w u v t : ℂ} (un : ‖u‖=1) (vn : ‖v‖=1)
    (tn : ‖t‖=1) (wn : ‖w‖=1) (ur : u^N=1) (vr : v^N=1) (tr : t^N=1)
    (hit : dist w t=dist u v) : w^N=1 := by
  obtain ⟨z,zr,eq|eq⟩ := Erdos132.DihedralSpokes.same_radius (p:=u) (q:=w) (x:=v) (y:=t) vn tn
    vr tr (wn.trans un.symm) hit
  · rw [eq,mul_pow,zr,ur,one_mul]
  · rw [eq,mul_pow,zr,← map_pow,ur,map_one,one_mul]

end Erdos132.DiameterObserverReflection
#print axioms Erdos132.DiameterObserverReflection.mirror_mate
#print axioms Erdos132.DiameterObserverReflection.normalized_fiber_le_two
#print axioms Erdos132.DiameterObserverReflection.saturated_root_reflection
#print axioms Erdos132.DiameterObserverReflection.radius_of_one_extra
#print axioms Erdos132.DiameterObserverReflection.root_of_old_chord

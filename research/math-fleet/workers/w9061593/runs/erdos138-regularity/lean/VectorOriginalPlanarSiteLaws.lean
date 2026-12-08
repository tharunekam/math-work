import OriginalPlanarSiteLaws

namespace E138Regularity.PhysicalProbeSampling
open Finset

/-- The two original vector-valued six-term laws imply every original marked
horizontal/vertical pair law and every six-term anchor law consumed by
the physical extraction, even for empty individual fibers. -/
theorem vector_original_planar_site_laws {I : Type} {p out : ℕ} [Fact p.Prime]
    (A : Finset (Fin 2 → ZMod p)) (ξ : (Fin 2 → ZMod p) → I → ZMod out)
    (horizontal : ∀ z, IsAddFreimanHom 6 {x : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ A}
      Set.univ (fun x => ξ ![x,z]))
    (vertical : ∀ x, IsAddFreimanHom 6 {z : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ A}
      Set.univ (fun z => ξ ![x,z])) :
    let D := originalPlanarSites A
    let F := fun (x : Fin 1 → ZMod p) (z : ZMod p) => ξ ![x 0,z]
    D.card=A.card ∧
    (∀ z i w, IsAddFreimanHom 2 {t | (Function.update w i t,z) ∈ D}
      Set.univ (fun t => F (Function.update w i t) z)) ∧
    (∀ w, IsAddFreimanHom 2 {z | (w,z) ∈ D} Set.univ (F w)) ∧
    ∀ w, IsAddFreimanHom 6 ((originalAnchorHeights D w : Finset (ZMod p)) : Set (ZMod p))
      Set.univ (F w) := by
  classical
  intro D F
  have vSix (w : Fin 1 → ZMod p) : IsAddFreimanHom 6 {z | (w,z) ∈ D} Set.univ (F w) := by
    have sets : {z | (w,z) ∈ D}={z : ZMod p | (![w 0,z] : Fin 2 → ZMod p) ∈ A} :=
      Set.ext (fun z => original_planar_sites_exact A w z)
    rw [sets]
    exact vertical (w 0)
  refine ⟨card_map _,?_,fun w => IsAddFreimanHom.mono (by decide : 2≤6) (vSix w),?_⟩
  · intro z i w
    have same : i=0 := Subsingleton.elim _ _
    subst i
    have sets : {t | (Function.update w 0 t,z) ∈ D}={t : ZMod p | (![t,z] : Fin 2 → ZMod p) ∈ A} := by
      ext t
      simpa only [Set.mem_setOf_eq,Function.update_self] using original_planar_sites_exact A (Function.update w 0 t) z
    rw [sets]
    simpa only [F,Function.update_self] using
      IsAddFreimanHom.mono (by decide : 2≤6) (horizontal z)
  · intro w
    have sets : ((originalAnchorHeights D w : Finset (ZMod p)) : Set (ZMod p))={z | (w,z) ∈ D} := by
      ext z
      simp only [originalAnchorHeights,Finset.mem_coe,mem_filter,mem_univ,true_and,Set.mem_setOf_eq]
    rw [sets]
    exact vSix w

end E138Regularity.PhysicalProbeSampling

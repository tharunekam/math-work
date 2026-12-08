import OriginalDenseInputYieldsTruePackage
import RegisterGenuineGlobalPlanarPackages

namespace E138Regularity.PhysicalProbeSampling
open Finset

/-- Split the original two-dimensional point into the one transverse
coordinate and its actual height, with an exact inverse. -/
def originalPlanarSiteEquiv (p : ℕ) :
    ((Fin 1 → ZMod p) × ZMod p) ≃ (Fin 2 → ZMod p) where
  toFun w := ![w.1 0,w.2]
  invFun x := (originalOneCoordinate (x 0),x 1)
  left_inv w := by
    apply Prod.ext
    · exact funext (fun j => congrArg w.1 (Subsingleton.elim 0 j))
    · rfl
  right_inv x := by
    funext i
    fin_cases i <;> rfl

noncomputable def originalPlanarSites {p : ℕ} (A : Finset (Fin 2 → ZMod p)) :
    Finset ((Fin 1 → ZMod p) × ZMod p) :=
  A.map (originalPlanarSiteEquiv p).symm.toEmbedding

theorem original_planar_sites_exact {p : ℕ} (A : Finset (Fin 2 → ZMod p))
    (x : Fin 1 → ZMod p) (z : ZMod p) :
    (x,z) ∈ originalPlanarSites A ↔ (![x 0,z] : Fin 2 → ZMod p) ∈ A := by
  let e := originalPlanarSiteEquiv p
  change (x,z) ∈ A.map e.symm.toEmbedding ↔ e (x,z) ∈ A
  constructor
  · rintro h
    obtain ⟨w,hw,eq⟩ := mem_map.mp h
    have heq : e.symm w=(x,z) := eq
    rw [←heq,e.apply_symm_apply]
    exact hw
  · intro h
    exact mem_map.mpr ⟨e (x,z),h,e.symm_apply_apply _⟩

private theorem scalar_planar_law_constant_coordinate {p : ℕ} {n : ℕ} {S : Set (ZMod p)}
    {f : ZMod p → ZMod p} (h : IsAddFreimanHom n S Set.univ f) :
    IsAddFreimanHom n S Set.univ (fun x (_ : Unit) => f x) := by
  let c : ZMod p →+ (Unit → ZMod p) :=
    { toFun := fun z _ => z
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have constLaw : IsAddFreimanHom n (Set.univ : Set (ZMod p)) Set.univ c :=
    AddHomClass.isAddFreimanHom c (fun _ _ => Set.mem_univ _)
  exact constLaw.comp h

/-- The two original scalar six-term laws imply every original marked
horizontal/vertical pair law and every six-term anchor law consumed by
the physical extraction, even for empty individual fibers. -/
theorem original_planar_site_laws {p : ℕ} [Fact p.Prime]
    (A : Finset (Fin 2 → ZMod p)) (ξ : (Fin 2 → ZMod p) → ZMod p)
    (horizontal : ∀ z, IsAddFreimanHom 6 {x : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ A}
      Set.univ (fun x => ξ ![x,z]))
    (vertical : ∀ x, IsAddFreimanHom 6 {z : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ A}
      Set.univ (fun z => ξ ![x,z])) :
    let D := originalPlanarSites A
    let F := fun (x : Fin 1 → ZMod p) (z : ZMod p) (_ : Unit) => ξ ![x 0,z]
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
    exact scalar_planar_law_constant_coordinate (vertical (w 0))
  refine ⟨card_map _,?_,fun w => IsAddFreimanHom.mono (by decide : 2≤6) (vSix w),?_⟩
  · intro z i w
    have same : i=0 := Subsingleton.elim _ _
    subst i
    have sets : {t | (Function.update w 0 t,z) ∈ D}={t : ZMod p | (![t,z] : Fin 2 → ZMod p) ∈ A} := by
      ext t
      simpa only [Set.mem_setOf_eq,Function.update_self] using original_planar_sites_exact A (Function.update w 0 t) z
    rw [sets]
    simpa only [F,Function.update_self] using
      scalar_planar_law_constant_coordinate (IsAddFreimanHom.mono (by decide : 2≤6) (horizontal z))
  · intro w
    have sets : ((originalAnchorHeights D w : Finset (ZMod p)) : Set (ZMod p))={z | (w,z) ∈ D} := by
      ext z
      simp only [originalAnchorHeights,Finset.mem_coe,mem_filter,mem_univ,true_and,Set.mem_setOf_eq]
    rw [sets]
    exact vSix w

end E138Regularity.PhysicalProbeSampling

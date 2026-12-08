import AnchoredFreimanLines

open scoped BigOperators Pointwise
open Finset Classical E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- The same genuine frequency section can be passed to a lower-dimensional
physical covering theorem after translating the directions by the actual
chosen corner origin. Its density and all six-term coordinate laws survive. -/
theorem translate_true_generator_model {p n : ℕ} [Fact p.Prime]
    (ξ : (Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ)
    (S : Finset (Fin (n+1) → ZMod p)) (o : Fin (n+1) → ZMod p)
    (laws : ∀ i, FrequencyLines ξ (Equiv.swap 0 i) S) :
    let D := S.image (fun h => o+h)
    let f := fun x => AddChar.zmodAddEquiv.symm (ξ (x-o))
    D.card=S.card ∧
      (∀ h ∈ S, o+h ∈ D ∧ f (o+h)=AddChar.zmodAddEquiv.symm (ξ h)) ∧
      ∀ i w, IsAddFreimanHom 6 {t | Function.update w i t ∈ D} Set.univ
        (fun t => f (Function.update w i t)) := by
  classical
  intro D f
  have back (x : Fin (n+1) → ZMod p) : x ∈ D ↔ x-o ∈ S := by
    constructor
    · rintro hx
      obtain ⟨h,hh,rfl⟩ := mem_image.mp hx
      simpa only [add_sub_cancel_left] using hh
    · intro hh
      exact mem_image.mpr ⟨x-o,hh,by abel⟩
  refine ⟨card_image_of_injective _ (fun _ _ eq => add_left_cancel eq),?_,?_⟩
  · intro h hh
    exact ⟨mem_image_of_mem _ hh,by simp [f,add_comm]⟩
  · intro i w
    have transport (t : ZMod p) : Function.update w i t-o=Function.update (w-o) i (-o i+t) := by
      funext j
      by_cases same : j=i
      · subst j
        simp [sub_eq_add_neg,add_comm]
      · simp [Function.update_of_ne same]
    let U : Set (ZMod p) := {t | Function.update w i t ∈ D}
    let V : Set (ZMod p) := {t | Function.update (w-o) i t ∈ S}
    have map : Set.MapsTo (fun t => -o i+t) U V := by
      intro t ht
      change Function.update (w-o) i (-o i+t) ∈ S
      rw [←transport]
      exact (back _).mp ht
    have constant : IsAddFreimanHom 6 U Set.univ (fun _ => -o i) := isAddFreimanHom_const (Set.mem_univ _)
    have identity : IsAddFreimanHom 6 U Set.univ (id : ZMod p → ZMod p) := isAddFreimanHom_id (Set.subset_univ _)
    have sum : IsAddFreimanHom 6 U Set.univ (fun t => -o i+t) :=
      (constant.add identity).superset (Set.subset_univ _)
    have shift : IsAddFreimanHom 6 U V (fun t => -o i+t) := IsAddFreimanHom.subset Set.Subset.rfl sum map
    have composed := (intrinsic_frequency_line_hom ξ S laws i (w-o)).comp shift
    simpa only [Function.comp_apply,f,transport] using composed

end E138Regularity.PhysicalProbeSampling

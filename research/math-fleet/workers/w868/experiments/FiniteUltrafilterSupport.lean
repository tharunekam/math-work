module
prelude
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Finset.Sort

@[expose] public section
open Filter

namespace W868.UltrafilterSupport

variable {I : Type*}

private theorem hasRepresentative (U : Ultrafilter I) (q : Germ (U : Filter I) ℕ) :
    ∃ f : I → ℕ, Germ.ofFun f = q :=
  Germ.inductionOn q (fun f => ⟨f,rfl⟩)

noncomputable def coordRep (U : Ultrafilter I) (q : Germ (U : Filter I) ℕ) : I → ℕ :=
  (hasRepresentative U q).choose

theorem ofFun_coordRep (U : Ultrafilter I) (q : Germ (U : Filter I) ℕ) :
    Germ.ofFun (coordRep U q) = q := (hasRepresentative U q).choose_spec

theorem coordRep_ofFun (U : Ultrafilter I) (f : I → ℕ) :
    coordRep U (Germ.ofFun f) =ᶠ[(U : Filter I)] f :=
  Germ.coe_eq.mp (ofFun_coordRep U (Germ.ofFun f))

/-- The coordinate germs in an eventually n-element support form an n-element set. -/
theorem finite_support (U : Ultrafilter I) (F : I → Finset ℕ) (n : ℕ)
    (h : ∀ᶠ i in (U : Filter I), (F i).card = n) :
    ∃ S : Finset (Germ (U : Filter I) ℕ), S.card = n ∧
      ∀ q, q ∈ S ↔ ∀ᶠ i in (U : Filter I), coordRep U q i ∈ F i := by
  classical
  let entry (k : Fin n) (i : I) : ℕ :=
    if hi : (F i).card = n then ((F i).orderIsoOfFin hi k).val else 0
  have entry_good (k : Fin n) (i : I) (hi : (F i).card = n) :
      entry k i = ((F i).orderIsoOfFin hi k).val := by
    dsimp only [entry]
    split
    · rfl
    · rename_i bad
      exact (bad hi).elim
  let toGerm (k : Fin n) : Germ (U : Filter I) ℕ := Germ.ofFun (entry k)
  have injective : Function.Injective toGerm := by
    intro j k eq
    have he : entry j =ᶠ[(U : Filter I)] entry k := Germ.coe_eq.mp eq
    obtain ⟨i,hi,hjk⟩ := (h.and he).exists
    apply ((F i).orderIsoOfFin hi).injective
    apply Subtype.ext
    simpa only [entry_good j i hi, entry_good k i hi] using hjk
  let emb : Fin n ↪ Germ (U : Filter I) ℕ := ⟨toGerm, injective⟩
  refine ⟨Finset.univ.map emb, by simp, ?_⟩
  intro q
  constructor
  · intro hq
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hq
    have he : coordRep U (emb k) =ᶠ[(U : Filter I)] entry k := coordRep_ofFun U (entry k)
    exact (h.and he).mono fun i ⟨hi,hk⟩ => by
      rw [hk, entry_good k i hi]
      exact ((F i).orderIsoOfFin hi k).property
  · intro hq
    have existsSlot : ∀ᶠ i in (U : Filter I), ∃ k : Fin n, entry k i = coordRep U q i :=
      (h.and hq).mono fun i ⟨hi,hm⟩ => by
        let x : F i := ⟨coordRep U q i, hm⟩
        refine ⟨((F i).orderIsoOfFin hi).symm x, ?_⟩
        rw [entry_good _ i hi]
        exact congrArg Subtype.val (((F i).orderIsoOfFin hi).apply_symm_apply x)
    obtain ⟨k,hk⟩ := Ultrafilter.eventually_exists_iff.mp existsSlot
    refine Finset.mem_map.mpr ⟨k, Finset.mem_univ _, ?_⟩
    exact (Germ.coe_eq.mpr hk).trans (ofFun_coordRep U q)

end W868.UltrafilterSupport

#print axioms W868.UltrafilterSupport.coordRep_ofFun
#print axioms W868.UltrafilterSupport.finite_support

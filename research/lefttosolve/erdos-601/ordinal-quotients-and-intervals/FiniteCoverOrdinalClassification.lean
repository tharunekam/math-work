import FiniteCoverOrderCopies
import LimitOrdinalDeletion

namespace OrdinalRay

open Ordinal Set SimpleGraph

/-- All graphs with a finite vertex cover admit an independent set of the
original order type exactly for zero, one and limit order types. -/
theorem finite_cover_classification {I : Type} [LinearOrder I] [WellFoundedLT I] :
    (∀ (G : SimpleGraph I) (C : Set I), C.Finite →
      (∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C) →
      ∃ S : Set I, typeLT S = typeLT I ∧ G.IsIndepSet S) ↔
    Subsingleton I ∨ Order.IsSuccPrelimit (typeLT I) := by
  classical
  have univ_ord : typeLT (Set.univ : Set I) = typeLT I := by
    refine le_antisymm (Ordinal.type_set_le _) (Ordinal.type_le_iff'.mpr ⟨?_⟩)
    exact RelEmbedding.ofMonotone (fun x : I => (⟨x,Set.mem_univ x⟩ : (Set.univ : Set I)))
      (fun _ _ h => h)
  constructor
  · intro force
    by_cases small : Subsingleton I
    · exact Or.inl small
    refine Or.inr ?_
    by_contra succ
    have maximum : ∃ t : I, ∀ x, x ≤ t := by
      by_contra none
      have nm : NoMaxOrder I := ⟨fun x => by
        by_contra no
        exact none ⟨x,fun y => le_of_not_gt (fun gt => no ⟨y,gt⟩)⟩⟩
      exact succ (Ordinal.isSuccPrelimit_type_lt_iff.mpr nm)
    obtain ⟨t,last⟩ := maximum
    let C : Set I := {t}
    have nonempty : Cᶜ.Nonempty := by
      by_contra no
      have all (x : I) : x = t := by
        by_contra ne
        exact no ⟨x,ne⟩
      exact small ⟨fun x y => (all x).trans (all y).symm⟩
    obtain ⟨S,ord,ind⟩ := force (coverSplit C) C (Set.finite_singleton t) (fun _ _ h => h.2)
    have upper := (cover_split_maximum C nonempty).2 S ind
    have initial : Cᶜ = Set.Iio t := by
      ext x
      exact ⟨fun ne => (last x).lt_of_ne ne,fun lt => lt.ne⟩
    rw [ord,initial,Ordinal.type_Iio_lt] at upper
    exact (Ordinal.typein_lt_type _ _).not_ge upper
  · rintro (small | lim) G C fin cover
    · let := small
      exact ⟨Set.univ,univ_ord,fun _ _ _ _ ne _ => ne (Subsingleton.elim _ _)⟩
    · have ord := typeLT_delete_finite_of_prelimit (Set.univ : Set I) (univ_ord ▸ lim) fin.toFinset
      have eq : (Set.univ : Set I) \ (fin.toFinset : Set I) = Cᶜ := by ext x; simp
      rw [eq,univ_ord] at ord
      exact ⟨Cᶜ,ord,fun _ hx _ hy _ adj => (cover _ _ adj).elim hx hy⟩

end OrdinalRay

#print axioms OrdinalRay.finite_cover_classification

import SingularFreeRows
import SingularMappingCardinals
import SingularMappingTransport

/-! A full-size free set obtained by collecting independently thinned rows. -/

namespace OrdinalRay

open Set Cardinal Ordinal
open scoped Cardinal

/-- Enumerate exactly the elements of a countable set, including the empty case. -/
theorem exactly_enumerate_set {V : Type} (S : Set V) (small : S.Countable) :
    ∃ out : ℕ → Option V, ∀ y, y ∈ S ↔ ∃ n, out n = some y := by
  classical
  by_cases ne : S.Nonempty
  · obtain ⟨f, onto⟩ := small.exists_surjective ne
    refine ⟨fun n => some (f n).val, ?_⟩
    intro y
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := onto ⟨y, hy⟩
      exact ⟨n, congrArg some (congrArg Subtype.val hn)⟩
    · rintro ⟨n, h⟩
      exact Option.some.inj h ▸ (f n).property
  · refine ⟨fun _ => none, ?_⟩
    intro y
    constructor
    · intro h
      exact (ne ⟨y,h⟩).elim
    · rintro ⟨n, h⟩
      cases h

/-- A family of small regular-width rows whose sum reaches κ and whose
cofinalities accommodate one intermediate cutoff order yields a full free set. -/
theorem free_set_from_cofinal_rows {V I Z : Type} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder I] [WellFoundedLT I] [LinearOrder Z] [Nonempty Z]
    (κ : Cardinal.{0}) (unc : ℵ₀ < κ) (large : κ ≤ #V)
    (width : ∀ i : I, #({j : I // j < i}) < κ.ord.cof)
    (fewRows : #I < Order.cof Z) (fewHits : ℵ₀ < Order.cof Z)
    (m : I → Cardinal.{0}) (short : ∀ i, m i < κ)
    (cofRows : ∀ i, ℵ₁ < (m i).ord.cof)
    (wide : ∀ i, #Z < (m i).ord.cof) (total : κ ≤ #(Σ i : I, (m i).ord.ToType))
    (F : V → Set V) (small : ∀ x, (F x).Countable) :
    ∃ A : Set V, κ ≤ #A ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ F x := by
  classical
  let R (i : I) := (m i).ord.ToType
  obtain ⟨put, within, forward⟩ := choose_free_rows κ unc large width m short cofRows F small
  choose out enum using fun x => exactly_enumerate_set (F x) (small x)
  have thin (i : I) (rank : R i → Z) : ∃ C : HajnalColumns Z (R i),
      ∀ z x, rank (C.put z x) = C.cutoff := by
    apply full_monochromatic_columns _ _ rank
    · have h := Cardinal.aleph0_lt_aleph_one.le.trans ((cofRows i).le.trans (Cardinal.cof_ord_le _))
      simpa [R] using h
    · simpa [R] using wide i
  obtain ⟨keep, inj, free⟩ := free_union_of_disjoint_rows
    (fun i j : I => i < j) wellFounded_lt lt_trichotomy (fun a b : Z => a < b)
    (fun _ _ => lt_asymm) (Classical.choice inferInstance)
    (strict_bound_of_small_domain (by simpa using fewHits))
    (strict_bound_of_small_domain fewRows) thin put (fun _ _ h => put.injective h) out
    (fun i x y ne n hits => within i x y ne ((enum _ _).mpr ⟨n,hits⟩))
    (fun i j ij x y n hits => forward i j ij x y ((enum _ _).mpr ⟨n,hits⟩))
  refine ⟨Set.range keep, ?_, ?_⟩
  · rw [Cardinal.mk_range_eq keep (fun {_ _} h => inj _ _ h)]
    exact total
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ne edge
    obtain ⟨n, hn⟩ := (enum _ _).mp edge
    exact free a b (fun eq => ne (congrArg keep eq)) n hn

end OrdinalRay

#print axioms OrdinalRay.exactly_enumerate_set
#print axioms OrdinalRay.free_set_from_cofinal_rows

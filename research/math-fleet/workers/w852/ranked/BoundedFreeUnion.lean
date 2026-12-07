import BoundedFreeReservoir
import SingularFreeRows
import SingularMappingCardinals
import SingularMappingTransport

/-! Assemble a full free subset from a cofinal family of bounded-degree rows. -/

namespace OrdinalRay

open Set Cardinal Ordinal
open scoped Cardinal

/-- A family of small regular-width rows whose sum reaches κ and whose
cofinalities accommodate one intermediate cutoff order yields a full free set. -/
theorem free_set_from_bounded_rows {V I Z : Type} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder I] [WellFoundedLT I] [LinearOrder Z] [Nonempty Z]
    (μ κ : Cardinal.{0}) (infinite : ℵ₀ ≤ μ) (degree : μ < κ) (large : κ ≤ #V)
    (width : ∀ i : I, #({j : I // j < i}) < κ.ord.cof)
    (fewRows : #I < Order.cof Z) (fewHits : μ < Order.cof Z)
    (m : I → Cardinal.{0}) (short : ∀ i, m i < κ)
    (cofRows : ∀ i, Order.succ μ < (m i).ord.cof)
    (wide : ∀ i, #Z < (m i).ord.cof) (total : κ ≤ #(Σ i : I, (m i).ord.ToType))
    (F : V → Set V) (small : ∀ x, #(F x) ≤ μ) :
    ∃ A : Set V, κ ≤ #A ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ F x := by
  classical
  let R (i : I) := (m i).ord.ToType
  obtain ⟨put, within, forward⟩ := choose_rows_from_reservoirs κ (infinite.trans degree.le) large width m short F
    (fun i f => bounded_row_deletion_small μ κ infinite degree (by simpa using short i) f F small)
    (fun i A h => free_row_of_bounded_map μ (m i) infinite (cofRows i) A h F small)
  let J := μ.ord.ToType
  have cardJ : #J = μ := by simp [J]
  let e (x : V) : F x ↪ J := ((Cardinal.le_def (F x) J).mp (by rw [cardJ]; exact small x)).some
  obtain ⟨out, enum⟩ := enumerate_injected_successors (fun x y => y ∈ F x)
    (fun x y => e x y) (fun x _ _ eq => (e x).injective eq)
  have thin (i : I) (rank : R i → Z) : ∃ C : HajnalColumns Z (R i),
      ∀ z x, rank (C.put z x) = C.cutoff := by
    apply full_monochromatic_columns _ _ rank
    · have h := (infinite.trans (Order.le_succ μ)).trans ((cofRows i).le.trans (Cardinal.cof_ord_le _))
      simpa [R] using h
    · simpa [R] using wide i
  obtain ⟨keep, inj, free⟩ := free_union_of_indexed_rows
    (fun i j : I => i < j) wellFounded_lt lt_trichotomy (fun a b : Z => a < b)
    (fun _ _ => lt_asymm) (Classical.choice inferInstance)
    (strict_bound_of_small_domain (A := J) (Z := Z) (by rwa [cardJ]))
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

#print axioms OrdinalRay.free_set_from_bounded_rows

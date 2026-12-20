import SmallCardinalUnions

namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

/-- A set mapping with uniformly bounded images has small forward-closed
neighborhoods around individual points, even at singular bounds. -/
theorem small_forward_closed_envelope {I : Type} {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ)
    (T : I → Set I) (small : ∀ i, #(T i) ≤ κ) (x : I) :
    ∃ B : Set I, x ∈ B ∧ #B ≤ κ ∧ ∀ i ∈ B, T i ⊆ B := by
  let level : ℕ → Set I := Nat.rec {x} (fun _ D => ⋃ i : D, T i.val)
  have sizes (n : ℕ) : #(↥(level n)) ≤ κ := by
    induction n with
    | zero =>
      change #({x} : Set I) ≤ κ
      rw [Cardinal.mk_singleton]
      exact Cardinal.one_lt_aleph0.le.trans infinite
    | succ n ih => exact mk_iUnion_le_infinite_cardinal infinite ih _ (fun i => small i.val)
  refine ⟨⋃ n, level n,Set.mem_iUnion.mpr ⟨0,Set.mem_singleton x⟩,
    mk_iUnion_le_infinite_cardinal infinite (by simpa only [Cardinal.mk_nat] using infinite) level sizes,?_⟩
  intro i hi j hj
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hi
  exact Set.mem_iUnion.mpr ⟨n+1,Set.mem_iUnion.mpr ⟨⟨i,hn⟩,hj⟩⟩

/-- A block of size at most κ can be given distinct colors outside any set
of at most κ forbidden colors from a larger palette. -/
theorem embed_outside_small_palette {B C : Type} {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ)
    (block : #B ≤ κ) (palette : κ < #C) (F : Set C) (small : #F ≤ κ) :
    Nonempty (B ↪ ↥(Fᶜ : Set C)) := by
  apply (Cardinal.le_def _ _).1
  by_contra! few
  have cov : #C ≤ #F + #(Fᶜ : Set C) := by
    simpa only [Set.union_compl_self,Cardinal.mk_univ] using
      (Cardinal.mk_union_le F (Fᶜ : Set C))
  exact palette.not_ge (cov.trans ((add_le_add small (few.le.trans block)).trans
    (Cardinal.add_eq_self infinite).le))

end OrdinalRay

#print axioms OrdinalRay.small_forward_closed_envelope
#print axioms OrdinalRay.embed_outside_small_palette

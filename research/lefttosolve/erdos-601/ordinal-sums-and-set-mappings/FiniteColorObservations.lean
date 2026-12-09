import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular

namespace OrdinalRay

open Set Cardinal
open scoped Cardinal

/-- A selection principle for disjoint infinite sets of arbitrary sizes preserves
the size of every infinite union of fibers of a single finite coloring, all at once. -/
theorem preserve_finite_color_observations {V L : Type} [Finite L] (good : Set V → Prop)
    (select : ∀ (J : Type) [Fintype J] (D : J → Set V),
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) → (∀ i, ℵ₀ ≤ #(D i)) →
      ∃ S : Set V, good S ∧ ∀ i, #(D i) ≤ #(S ∩ D i : Set V))
    (c : V → L) :
    ∃ S : Set V, good S ∧ ∀ T : Set L, ℵ₀ ≤ #(c ⁻¹' T) →
      #(c ⁻¹' T) ≤ #(S ∩ c ⁻¹' T : Set V) := by
  classical
  let D (l : L) : Set V := c ⁻¹' {l}
  let J := {l : L // ℵ₀ ≤ #(D l)}
  let _ : Fintype J := Fintype.ofFinite J
  have dis (i j : J) (ne : i ≠ j) : Disjoint (D i.val) (D j.val) := by
    apply Set.disjoint_left.mpr
    intro x xi xj
    exact ne (Subtype.ext ((show c x = i.val from xi).symm.trans xj))
  obtain ⟨S,ok,hit⟩ := select J (fun l => D l.val) dis (fun l => l.property)
  refine ⟨S,ok,?_⟩
  intro T inf
  let A := c ⁻¹' T
  have cof : ℵ₀ ≤ (#A).ord.cof := Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord inf))
  have few : #L < (#A).ord.cof := (Cardinal.lt_aleph0_iff_finite.mpr inferInstance).trans_le cof
  obtain ⟨l,B,sub,big,constant⟩ := Cardinal.infinite_pigeonhole_set (fun x : A => c x.val)
    (#A) le_rfl inf few
  have contained : B ⊆ D l := fun _ h => constant h
  have size : #A ≤ #(D l) := big.trans (Cardinal.mk_le_mk_of_subset contained)
  let j : J := ⟨l,inf.trans size⟩
  have nonempty : Nonempty B := Cardinal.mk_ne_zero_iff.mp (ne_of_gt (Cardinal.aleph0_pos.trans_le (inf.trans big)))
  let b := Classical.choice nonempty
  have belongs : l ∈ T := (constant b.property) ▸ (sub b.property)
  refine size.trans ((hit j).trans (Cardinal.mk_le_mk_of_subset ?_))
  rintro x ⟨hx,hl⟩
  refine ⟨hx,?_⟩
  change c x ∈ T
  rw [show c x = l from hl]
  exact belongs

/-- Transfer disjoint full-cardinality selection to arbitrary finite families,
allowing arbitrary overlaps and a different infinite size in every row. -/
theorem preserve_overlapping_finite_family {V I : Type} [Finite I] (good : Set V → Prop)
    (select : ∀ (J : Type) [Fintype J] (D : J → Set V),
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) → (∀ i, ℵ₀ ≤ #(D i)) →
      ∃ S : Set V, good S ∧ ∀ i, #(D i) ≤ #(S ∩ D i : Set V))
    (A : I → Set V) :
    ∃ S : Set V, good S ∧ ∀ i, ℵ₀ ≤ #(A i) → #(A i) ≤ #(S ∩ A i : Set V) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let c (x : V) (i : I) : Bool := decide (x ∈ A i)
  obtain ⟨S,ok,hit⟩ := preserve_finite_color_observations good select c
  refine ⟨S,ok,?_⟩
  intro i
  let T : Set (I → Bool) := {p | p i = true}
  have eq : c ⁻¹' T = A i := by ext x; simp [c,T]
  simpa only [eq] using hit T

end OrdinalRay

#print axioms OrdinalRay.preserve_finite_color_observations
#print axioms OrdinalRay.preserve_overlapping_finite_family

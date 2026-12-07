import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Fin.Tuple.Basic

/-! Dimension drop and linear avoidance on a Noetherian space. The scalar
field is infinite. The space can be empty or reducible. -/

namespace W863ComponentSections

open Set TopologicalSpace Topology

universe u v w

/-- Cutting a closed subset that contains no whole irreducible component
decreases any finite dimension bound by at least one. -/
theorem dimension_drop {X : Type u} [TopologicalSpace X] (Z : Set X) (closed : IsClosed Z)
    (proper : ∀ T ∈ irreducibleComponents X, ¬ T ⊆ Z)
    {k : ℕ} (bound : topologicalKrullDim X ≤ k) : topologicalKrullDim Z < k := by
  change Order.krullDim (IrreducibleCloseds Z) < (k : WithBot ℕ∞)
  apply Order.krullDim_lt_coe_iff.mpr
  intro s
  let f := IrreducibleCloseds.map (Subtype.val : Z → X) continuous_subtype_val
  have mono : StrictMono f :=
    IrreducibleCloseds.map_strictMono_of_isInducing IsInducing.subtypeVal
  let r := s.map f mono
  have inside : (r.last : Set X) ⊆ Z := by
    change closure ((Subtype.val : Z → X) '' (s.last : Set Z)) ⊆ Z
    apply closure_minimal _ closed
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  obtain ⟨T, hT, hsub⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible _ r.last.isIrreducible
  let C : IrreducibleCloseds X := ⟨T, hT.1, isClosed_of_mem_irreducibleComponents T hT⟩
  have higher : r.last < C := lt_of_le_not_ge hsub
    (fun rev => proper T hT (fun _ hx => inside (rev hx)))
  let extended := r.snoc C higher
  have le : (extended.length : WithBot ℕ∞) ≤ k :=
    (Order.LTSeries.length_le_krullDim extended).trans bound
  change ((s.length + 1 : ℕ) : WithBot ℕ∞) ≤ k at le
  exact Nat.lt_of_succ_le (Nat.cast_le.mp le)

variable {K : Type v} {V : Type w} [Field K] [Infinite K] [AddCommGroup V] [Module K V]

/-- One row can be chosen nonvanishing at a point of each component. -/
theorem exists_row {X : Type u} [TopologicalSpace X] [NoetherianSpace X]
    (B : X → Submodule K V) (proper : ∀ x, B x ≠ ⊤) :
    ∃ v : V, ∀ T ∈ irreducibleComponents X, ¬ T ⊆ {x | v ∈ B x} := by
  classical
  let : Fintype (irreducibleComponents X) :=
    (NoetherianSpace.finite_irreducibleComponents (α := X)).fintype
  let x (t : irreducibleComponents X) : X := t.property.1.nonempty.choose
  have hx (t : irreducibleComponents X) : x t ∈ t.val := t.property.1.nonempty.choose_spec
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun t : irreducibleComponents X => B (x t)) (fun t => proper (x t))
  exact ⟨v, fun T hT incl => hv ⟨T, hT⟩ (incl (hx ⟨T, hT⟩))⟩

/-- A pointwise nonvanishing linear system with closed zero loci has r
simultaneously detecting sections when the Krull dimension is below r. -/
theorem rows_of_dimension_lt (r : ℕ) :
    ∀ (X : Type u) [TopologicalSpace X] [NoetherianSpace X] (B : X → Submodule K V),
      (∀ x, B x ≠ ⊤) → (∀ v, IsClosed {x | v ∈ B x}) → topologicalKrullDim X < r →
      ∃ rows : Fin r → V, ∀ x, ∃ i, rows i ∉ B x := by
  induction r with
  | zero =>
    intro X _ _ B _ _ bound
    refine ⟨Fin.elim0, fun x => ?_⟩
    let t : IrreducibleCloseds X :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    exact (not_lt_of_ge (Order.krullDim_nonneg_iff.mpr ⟨t⟩)
      (show Order.krullDim (IrreducibleCloseds X) < 0 from bound)).elim
  | succ r ih =>
    intro X _ _ B proper closed bound
    obtain ⟨v, avoids⟩ := exists_row B proper
    let Z : Set X := {x | v ∈ B x}
    have dim : topologicalKrullDim X ≤ r := ENat.WithBot.lt_add_one_iff.mp
      (by simpa only [Nat.cast_succ] using bound)
    have next : topologicalKrullDim Z < r := dimension_drop Z (closed v) avoids dim
    obtain ⟨tail, detects⟩ := ih Z (fun x => B x.val) (fun x => proper x.val)
      (fun w => (closed w).preimage continuous_subtype_val) next
    refine ⟨Fin.cons v tail, fun x => ?_⟩
    by_cases hx : v ∈ B x
    · obtain ⟨i, hi⟩ := detects ⟨x, hx⟩
      exact ⟨i.succ, by simpa only [Fin.cons_succ] using hi⟩
    · exact ⟨0, by simpa only [Fin.cons_zero] using hx⟩

/-- A linear system on a Noetherian space of dimension at most k admits
k+1 rows with no common zero. -/
theorem detecting_rows {X : Type u} [TopologicalSpace X] [NoetherianSpace X]
    (B : X → Submodule K V) (proper : ∀ x, B x ≠ ⊤) (closed : ∀ v, IsClosed {x | v ∈ B x})
    (k : ℕ) (bound : topologicalKrullDim X ≤ k) :
    ∃ rows : Fin (k+1) → V, ∀ x, ∃ i, rows i ∉ B x := by
  apply rows_of_dimension_lt (k+1) X B proper closed
  simpa only [Nat.cast_succ] using ENat.WithBot.lt_add_one_iff.mpr bound

end W863ComponentSections

import RamseyMatrixGram
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

open Module

namespace RamseyIsotropic

variable {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]

/-- Some actual columns of a rectangular matrix determine equality of rows.
The number of probes equals its rank, independently of the field. -/
theorem determining_columns (A : Matrix ι κ F) :
    ∃ probe : Fin A.rank → κ, ∀ i j,
      (∀ h, A i (probe h) = A j (probe h)) → A.row i = A.row j := by
  classical
  let U := Submodule.span F (Set.range A.col)
  have mem (j : κ) : A.col j ∈ U := Submodule.subset_span (Set.mem_range_self j)
  let v (j : κ) : U := ⟨A.col j,mem j⟩
  have spans : Submodule.span F (Set.range v) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff U mem).mpr rfl
  let I : Set U := (linearIndepOn_empty F id).extend (Set.empty_subset (Set.range v))
  let b : Basis I F U := Basis.ofSpan spans.ge
  letI : Fintype I := @Fintype.ofFinite _ (Module.Finite.finite_basis b)
  have card : Fintype.card I = A.rank :=
    (Module.finrank_eq_card_basis b).symm.trans A.rank_eq_finrank_span_cols.symm
  let order : I ≃ Fin A.rank := Fintype.equivFinOfCardEq card
  have occurs (u : I) : ∃ j, v j = b u :=
    Basis.ofSpan_subset spans.ge (Set.mem_range_self u)
  let select (u : I) : κ := (occurs u).choose
  have selected (u : I) : v (select u) = b u := (occurs u).choose_spec
  refine ⟨fun h => select (order.symm h),?_⟩
  intro i j agree
  let ev (i : ι) : U →ₗ[F] F := (LinearMap.proj i).comp U.subtype
  have equal : ev i = ev j := by
    apply b.ext
    intro u
    rw [← selected u]
    change A i (select u) = A j (select u)
    simpa only [Equiv.symm_apply_apply] using agree (order u)
  funext c
  exact LinearMap.congr_fun equal (v c)

/-- Distinct binary rows of a field matrix fit in its rank-many bits,
including in positive characteristic. -/
theorem binary_row_capacity (A : Matrix ι κ F) (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    (distinct : Function.Injective A.row) : Fintype.card ι ≤ 2 ^ A.rank := by
  classical
  obtain ⟨probe,recover⟩ := determining_columns A
  let code : ι → Fin A.rank → Bool := fun i b => decide (A i (probe b) = 1)
  have inject : Function.Injective code := by
    intro i j same
    apply distinct
    apply recover i j
    intro b
    have eq : decide (A i (probe b) = 1) = decide (A j (probe b) = 1) := congrFun same b
    have iff := decide_eq_decide.mp eq
    rcases binary i (probe b) with zi | oi
    · rcases binary j (probe b) with zj | oj
      · exact zi.trans zj.symm
      · exact (iff.mpr oj).trans oj.symm
    · exact oi.trans (iff.mp oi).symm
  simpa using Fintype.card_le_of_injective code inject

/-- Any collection of distinct column patterns has size at most 2^rank.
In a Ramsey partition the columns are vertices and the rows are the chosen
independent representatives. -/
theorem binary_column_patterns {X : Type*} [Fintype X] (A : Matrix ι κ F)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) (rep : X → κ)
    (distinct : Function.Injective (A.col ∘ rep)) : Fintype.card X ≤ 2 ^ A.rank := by
  classical
  let B := A.submatrix id rep
  have card := binary_row_capacity B.transpose (fun j i => binary i (rep j)) distinct
  rw [B.rank_transpose] at card
  exact card.trans (Nat.pow_le_pow_right (by decide) (A.rank_submatrix_le id rep))

/-- One step of the isotropic recursion, on the actual finite matrix. The
same rank controls the minimum number of independent representatives, the
number of nonempty cells, and the rank left in every individual cell. -/
theorem binary_isotropic_partition {S : Type*} [Fintype S] [DecidableEq F] [DecidableEq ι]
    (A : Matrix ι ι F) (sym : A.IsSymm) (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    (e : S → ι) (distinct : Function.Injective (A.row ∘ e))
    (emptyBlock : ∀ a b, A (e a) (e b) = 0) :
    let B := A.submatrix e id
    Fintype.card S ≤ 2 ^ B.rank ∧ Nat.card (Set.range B.col) ≤ 2 ^ B.rank ∧
    ∀ anchor : ι,
      let v : {j : ι // ∀ a, A (e a) j = A (e a) anchor} → ι := Subtype.val
      (A.submatrix v v).rank + 2 * B.rank ≤ A.rank + 2 := by
  classical
  let B := A.submatrix e id
  let words := Set.range B.col
  letI : Fintype words := Fintype.ofFinite _
  let rep (x : words) : ι := x.property.choose
  have represents (x : words) : B.col (rep x) = x.val := x.property.choose_spec
  have unique : Function.Injective (B.col ∘ rep) := by
    intro x y h
    exact Subtype.ext ((represents x).symm.trans (h.trans (represents y)))
  have bits (a : S) (j : ι) : B a j = 0 ∨ B a j = 1 := binary (e a) j
  refine ⟨binary_row_capacity B bits distinct,?_,?_⟩
  · exact (Nat.card_eq_fintype_card.trans_le (binary_column_patterns B bits rep unique))
  · intro anchor
    let v : {j : ι // ∀ a, A (e a) j = A (e a) anchor} → ι := Subtype.val
    exact matrix_constant_cell A sym e v ⟨anchor,fun _ => rfl⟩ emptyBlock
      (fun a j => j.property a)

end RamseyIsotropic

#print axioms RamseyIsotropic.determining_columns
#print axioms RamseyIsotropic.binary_row_capacity
#print axioms RamseyIsotropic.binary_column_patterns
#print axioms RamseyIsotropic.binary_isotropic_partition

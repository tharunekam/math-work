import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Module LinearMap
open scoped BigOperators

namespace RamseyIsotropic

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Restrict to the orthogonal complement of a totally isotropic subspace.
The rank of the induced form drops by twice the isotropic dimension. -/
theorem orthogonal_rank_budget (B : LinearMap.BilinForm F V)
    (hn : B.Nondegenerate) (hr : B.IsRefl) (L : Submodule F V)
    (iso : L ≤ B.orthogonal L) :
    finrank F (LinearMap.range (B.restrict (B.orthogonal L))) +
      2 * finrank F L ≤ finrank F V := by
  let W := B.orthogonal L
  have inside : L ≤ W := iso
  have ortho : L ≤ B.orthogonal W := LinearMap.BilinForm.le_orthogonal_orthogonal hr
  have inker : L ≤ (LinearMap.ker (B.restrict W)).map W.subtype :=
    (le_inf inside ortho).trans (LinearMap.BilinForm.inf_orthogonal_self_le_ker_restrict hr)
  have dimker := Submodule.finrank_mono inker
  rw [Submodule.finrank_map_subtype_eq] at dimker
  have dimW : finrank F W = finrank F V - finrank F L :=
    LinearMap.BilinForm.finrank_orthogonal hn L
  have total := (B.restrict W).finrank_range_add_finrank_ker
  have leV := Submodule.finrank_le L
  change finrank F (LinearMap.range (B.restrict W)) + 2 * finrank F L ≤ finrank F V
  omega

/-- The actual matrix of pairings on any fiber inside the orthogonal
complement satisfies the same rank budget. Repeated vectors are allowed. -/
theorem gram_cell_rank_budget {ι : Type*} [Fintype ι] (B : LinearMap.BilinForm F V)
    (hn : B.Nondegenerate) (hr : B.IsRefl) (L : Submodule F V)
    (iso : L ≤ B.orthogonal L) (x : ι → B.orthogonal L) :
    (Matrix.of (fun i j : ι => B (x i).val (x j).val)).rank +
      2 * finrank F L ≤ finrank F V := by
  classical
  let W := B.orthogonal L
  let ev : ↥(LinearMap.range (B.restrict W)) →ₗ[F] (ι → F) :=
    { toFun := fun f j => f.val (x j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let M : Matrix ι ι F := Matrix.of fun i j => B (x i).val (x j).val
  have span : Submodule.span F (Set.range M.row) ≤ LinearMap.range ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨(B.restrict W) (x i),⟨x i,rfl⟩⟩,rfl⟩
  have cap : M.rank ≤ finrank F (LinearMap.range (B.restrict W)) := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (Submodule.finrank_mono span).trans ev.finrank_range_le
  exact (Nat.add_le_add_right cap _).trans (orthogonal_rank_budget B hn hr L iso)

/-- A fixed adjacency pattern on an isotropic span supplies its own kernel.
The estimate allows one rank for the common functional, including in
characteristic two. The all-zero pattern has the stronger preceding budget. -/
theorem constant_pattern_rank {ι : Type*} [Fintype ι] (B : LinearMap.BilinForm F V)
    (hn : B.Nondegenerate) (hr : B.IsRefl) (U : Submodule F V)
    (iso : U ≤ B.orthogonal U) (x : ι → V) (pattern : U →ₗ[F] F)
    (constant : ∀ i (u : U), B u.val (x i) = pattern u) :
    (Matrix.of (fun i j : ι => B (x i) (x j))).rank +
      2 * finrank F U ≤ finrank F V + 2 := by
  let L := (LinearMap.ker pattern).map U.subtype
  have inU : L ≤ U := by
    rintro _ ⟨u,_,rfl⟩
    exact u.property
  have isoL : L ≤ B.orthogonal L :=
    inU.trans (iso.trans (LinearMap.BilinForm.orthogonal_le inU))
  have inside (i : ι) : x i ∈ B.orthogonal L := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := hz
    exact (constant i u).trans hu
  let y : ι → B.orthogonal L := fun i => ⟨x i,inside i⟩
  have cell := gram_cell_rank_budget B hn hr L isoL y
  change (Matrix.of (fun i j : ι => B (x i) (x j))).rank +
    2 * finrank F L ≤ finrank F V at cell
  have dimL : finrank F L = finrank F (LinearMap.ker pattern) :=
    Submodule.finrank_map_subtype_eq U (LinearMap.ker pattern)
  have dimension := pattern.finrank_range_add_finrank_ker
  have scalar : finrank F (LinearMap.range pattern) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range pattern)
  omega

/-- D and d here are one less than the threshold dimension and selected
independent dimension, respectively. -/
theorem exponent_payment {D d r s : ℕ} (hd : D ≤ d) (hr : s+2*d ≤ r) :
    2*D*(d+1) + (D+1)*s ≤ (D+1)*r := by
  have weighted := Nat.mul_le_mul_left (D+1) hr
  nlinarith

/-- Exact integer recurrence, with every exponent cleared of denominators. -/
theorem cell_step {D d r s N C b : ℕ} (hd : D ≤ d) (hr : s+2*d ≤ r)
    (order : N ≤ 2^(d+1)*b) (child : b^(2*D) ≤ C^(2*D)*2^((D+1)*s)) :
    N^(2*D) ≤ C^(2*D)*2^((D+1)*r) := by
  calc
    N^(2*D) ≤ (2^(d+1)*b)^(2*D) := Nat.pow_le_pow_left order _
    _ = 2^((d+1)*(2*D))*b^(2*D) := by rw [mul_pow, ← pow_mul]
    _ ≤ 2^((d+1)*(2*D))*(C^(2*D)*2^((D+1)*s)) := Nat.mul_le_mul_left _ child
    _ = C^(2*D)*2^((d+1)*(2*D)+(D+1)*s) := by rw [pow_add]; ac_rfl
    _ ≤ C^(2*D)*2^((D+1)*r) := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      simpa only [Nat.mul_comm (d+1) (2*D)] using exponent_payment hd hr

/-- Strong induction gives the capacity theorem for all ranks once the
terminal threshold and isotropic partition hold at every node. -/
theorem recursive_capacity (D C : ℕ) (f : ℕ → ℕ)
    (step : ∀ r, f r ≤ C ∨ ∃ s d, D ≤ d ∧ s < r ∧ s+2*d ≤ r ∧ f r ≤ 2^(d+1)*f s)
    (r : ℕ) : (f r)^(2*D) ≤ C^(2*D)*2^((D+1)*r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases step r with terminal | ⟨s,d,hd,hs,drop,order⟩
    · exact (Nat.pow_le_pow_left terminal _).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    · exact cell_step hd drop order (ih s hs)

end RamseyIsotropic

#print axioms RamseyIsotropic.orthogonal_rank_budget
#print axioms RamseyIsotropic.gram_cell_rank_budget
#print axioms RamseyIsotropic.constant_pattern_rank
#print axioms RamseyIsotropic.exponent_payment
#print axioms RamseyIsotropic.cell_step
#print axioms RamseyIsotropic.recursive_capacity

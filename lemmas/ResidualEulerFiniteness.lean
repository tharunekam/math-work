import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finiteness of strict increases among Euler products with a bounded number of factors. -/
namespace ResidualEulerFiniteness

open scoped BigOperators

private theorem factor_antitone {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    ((q : ℚ)+1)/q ≤ ((p : ℚ)+1)/p := by
  have h₁ : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  have h₂ : (p : ℚ) ≤ q := Nat.cast_le.mpr hpq
  apply (div_le_div_iff₀ (h₁.trans_le h₂) h₁).mpr
  nlinarith

private theorem compare_products {k : ℕ} (u v : Fin k → ℚ)
    (hu : ∀ i, 0 ≤ u i) (huv : ∀ i, u i ≤ v i) :
    (∏ i, u i) ≤ ∏ i, v i := by
  classical
  have bounds (s : Finset (Fin k)) :
      0 ≤ s.prod u ∧ s.prod u ≤ s.prod v := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact ⟨mul_nonneg (hu i) ih.1,
        mul_le_mul (huv i) ih.2 ih.1 ((hu i).trans (huv i))⟩
  exact (bounds Finset.univ).2

/-- For a fixed tuple length, only finitely many values of a strictly
increasing sequence are products of these factors over positive integers. -/
theorem finite_tuple_products (k : ℕ) (f : ℕ → ℚ) (hf : StrictMono f) :
    {a : ℕ | ∃ v : Fin k → ℕ, (∀ i, 0 < v i) ∧
      f a = ∏ i, (((v i : ℕ) : ℚ)+1)/(v i : ℚ)}.Finite := by
  classical
  let T := {a : ℕ | ∃ v : Fin k → ℕ, (∀ i, 0 < v i) ∧
    f a = ∏ i, (((v i : ℕ) : ℚ)+1)/(v i : ℚ)}
  change T.Finite
  by_contra hinf
  have hT : T.Infinite := hinf
  let s : ℕ ↪ T := hT.natEmbedding T
  have repr (j : ℕ) : ∃ v : Fin k → ℕ, (∀ i, 0 < v i) ∧
      f (s j).val = ∏ i, (((v i : ℕ) : ℚ)+1)/(v i : ℚ) := (s j).property
  choose v hv heq using repr
  obtain ⟨m, n, hmn, hpair⟩ := wellQuasiOrdered_le
    (fun j : ℕ => ((s j).val, v j))
  have ha : (s m).val ≤ (s n).val := hpair.1
  have hne : (s m).val ≠ (s n).val := fun h => hmn.ne (s.injective (Subtype.ext h))
  have hlt := hf (lt_of_le_of_ne ha hne)
  have hprod : f (s n).val ≤ f (s m).val := by
    rw [heq n, heq m]
    apply compare_products
    · intro i
      positivity
    · intro i
      exact factor_antitone (hv m i) (hpair.2 i)
  exact (not_lt_of_ge hprod) hlt

/-- The bounded-cardinality conclusion applies to every finite set of positive
integers. In particular, it applies to finite sets of primes. -/
theorem finite_bounded_products (M : ℕ) (f : ℕ → ℚ) (hf : StrictMono f) :
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ M ∧ (∀ p ∈ S, 0 < p) ∧
      f a = ∏ p ∈ S, (((p : ℚ)+1)/(p : ℚ))}.Finite := by
  classical
  let T (k : Fin (M+1)) := {a : ℕ | ∃ v : Fin k.val → ℕ, (∀ i, 0 < v i) ∧
    f a = ∏ i, (((v i : ℕ) : ℚ)+1)/(v i : ℚ)}
  have hT : (⋃ k : Fin (M+1), T k).Finite :=
    Set.finite_iUnion (fun k => finite_tuple_products k.val f hf)
  apply hT.subset
  rintro a ⟨S, hcard, hpos, heq⟩
  let k : Fin (M+1) := ⟨S.card, by omega⟩
  let e : Fin k.val ≃ S := S.equivFin.symm
  apply Set.mem_iUnion.mpr
  refine ⟨k, fun i => (e i).val, fun i => hpos _ (e i).property, ?_⟩
  calc
    f a = ∏ p ∈ S, (((p : ℚ)+1)/(p : ℚ)) := heq
    _ = ∏ p : S, (((p.val : ℚ)+1)/(p.val : ℚ)) :=
      Finset.prod_subtype S (fun _ => Iff.rfl) (fun p : ℕ => ((p : ℚ)+1)/p)
    _ = _ := (e.prod_comp (fun p : S => ((p.val : ℚ)+1)/p.val)).symm

end ResidualEulerFiniteness

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.Tactic.NormNum

/-! Finite Tarski sign determination. Each query sums the integer sign of
one product, with exponents in {0, 1, 2}. The three interpolation rows
reconstruct the exact frequency of every sign vector. A finite sample may
index occurrences, so equal test tuples can have any multiplicity. -/

namespace W863TarskiSigns

open scoped BigOperators

variable {ι α β : Type*}

/-- The sign vector realized by one sample point. -/
noncomputable def profile (q : ι → α → ℝ) (x : α) : ι → SignType :=
  fun i => SignType.sign (q i x)

/-- The integer Tarski query for the product of the specified test powers. -/
noncomputable def query [Fintype ι] (s : Finset α) (q : ι → α → ℝ)
    (e : ι → Fin 3) : ℤ :=
  ∑ x ∈ s, (SignType.sign (∏ i, (q i x) ^ (e i).val) : ℤ)

/-- A histogram entry, counting points of the finite sample. -/
noncomputable def frequency [Fintype ι] (s : Finset α) (q : ι → α → ℝ)
    (σ : ι → SignType) : ℕ := by
  classical
  exact (s.filter fun x => profile q x = σ).card

private def moment [Fintype ι] (τ : ι → SignType) (e : ι → Fin 3) : ℤ :=
  ∏ i, (τ i : ℤ) ^ (e i).val

private theorem query_expanded [Fintype ι] (s : Finset α) (q : ι → α → ℝ) (e : ι → Fin 3) :
    query s q e = ∑ x ∈ s, moment (profile q x) e := by
  unfold query
  apply Finset.sum_congr rfl
  intro x _
  let h : ℝ →*₀ ℤ := (SignType.castHom : SignType →*₀ ℤ).comp signHom
  change h (∏ i, (q i x) ^ (e i).val) = ∏ i, (h (q i x)) ^ (e i).val
  simp only [map_prod, map_pow]

/-- Coefficients of the three indicator polynomials on {-1,0,1},
ordered by the exponent of the monomial. -/
def coefficient : SignType → Fin 3 → ℚ
  | .neg => ![0, -(1 / 2), 1 / 2]
  | .zero => ![1, 0, -1]
  | .pos => ![0, 1 / 2, 1 / 2]

private theorem one_test (σ τ : SignType) :
    (∑ e : Fin 3, coefficient σ e * ((τ : ℤ) : ℚ) ^ e.val) =
      if τ = σ then (1 : ℚ) else 0 := by
  cases σ <;> cases τ <;> decide +kernel

private theorem delta [Fintype ι] [DecidableEq ι] (σ τ : ι → SignType) :
    (∑ e : ι → Fin 3, (∏ i, coefficient (σ i) (e i)) * (moment τ e : ℚ)) =
      if τ = σ then (1 : ℚ) else 0 := by
  calc
    _ = ∑ e : ι → Fin 3, ∏ i, coefficient (σ i) (e i) * ((τ i : ℤ) : ℚ) ^ (e i).val := by
      simp only [moment, Int.cast_prod, Int.cast_pow, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ e : Fin 3, coefficient (σ i) e * ((τ i : ℤ) : ℚ) ^ e.val :=
      (Fintype.prod_sum (κ := fun _ : ι => Fin 3)
        (fun (i : ι) (e : Fin 3) => coefficient (σ i) e * ((τ i : ℤ) : ℚ) ^ e.val)).symm
    _ = ∏ i, (if τ i = σ i then (1 : ℚ) else 0) := by simp_rw [one_test]
    _ = _ := by
      by_cases equal : τ = σ
      · subst τ
        simp
      · obtain ⟨i, hi⟩ : ∃ i, τ i ≠ σ i := not_forall.mp (fun h => equal (funext h))
        rw [if_neg equal]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Decode a sign frequency directly from the table of integer queries. -/
noncomputable def reconstruct [Fintype ι] (Q : (ι → Fin 3) → ℤ) (σ : ι → SignType) : ℚ := by
  classical
  exact ∑ e : ι → Fin 3, (∏ i, coefficient (σ i) (e i)) * (Q e : ℚ)

theorem reconstruct_query [Fintype ι] (s : Finset α) (q : ι → α → ℝ) (σ : ι → SignType) :
    reconstruct (query s q) σ = (frequency s q σ : ℚ) := by
  classical
  unfold reconstruct
  simp only [query_expanded, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [delta σ]
  unfold frequency
  exact Finset.sum_boole _ _

/-- The reverse transform computes each integer query from the frequencies. -/
noncomputable def queryFromCounts [Fintype ι] (N : (ι → SignType) → ℕ) (e : ι → Fin 3) : ℤ := by
  classical
  exact ∑ σ : ι → SignType, (N σ : ℤ) * moment σ e

theorem query_from_frequency [Fintype ι] (s : Finset α) (q : ι → α → ℝ) (e : ι → Fin 3) :
    query s q e = queryFromCounts (frequency s q) e := by
  classical
  rw [query_expanded]
  unfold queryFromCounts
  calc
    _ = ∑ x ∈ s, ∑ σ : ι → SignType, if profile q x = σ then moment σ e else 0 := by
      simp
    _ = ∑ σ : ι → SignType, ∑ x ∈ s, if profile q x = σ then moment σ e else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [frequency, Finset.natCast_card_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : profile q x = σ <;> simp [h]

/-- Two finite samples have identical Tarski queries exactly when each sign
vector occurs equally often, even when their point types differ. -/
theorem queries_eq_iff [Fintype ι] (s : Finset α) (q : ι → α → ℝ)
    (t : Finset β) (r : ι → β → ℝ) :
    query s q = query t r ↔ frequency s q = frequency t r := by
  constructor
  · intro equal
    funext σ
    have h := (reconstruct_query s q σ).symm.trans <|
      (congrArg (fun Q => reconstruct Q σ) equal).trans (reconstruct_query t r σ)
    exact_mod_cast h
  · intro equal
    funext e
    rw [query_from_frequency s q e, query_from_frequency t r e, equal]

end W863TarskiSigns

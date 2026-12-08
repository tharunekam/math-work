import CompleteQuantitativePrimeFreimanCover

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators

noncomputable def uniformFreimanRank (η : ℝ) (r : ℕ) : ℕ :=
  ⌈128*(Real.log 2+((4096*r^2*(r+2)^2 : ℕ) : ℝ)*Real.log (1/η))⌉₊

/-- Replace every input-dependent Bohr rank and chord radius by explicit
parameters depending only on the common density floor and number of maps. -/
theorem uniform_rank_and_radius {I : Type*} [Fintype I] {α : I → ℝ} {η : ℝ} {r : ℕ}
    (positive : 0 < η) (floor : ∀ i, η ≤ α i) (size : I → ℕ)
    (individual : ∀ i, size i ≤ uniformFreimanRank (α i) r) :
    let T := uniformFreimanRank η r
    let R := max 1 ((Fintype.card I : ℝ)*(T:ℝ))
    let ρ := min 1 (η/(8*max 1 (T:ℝ)))
    1 ≤ R ∧ ((∑ i, size i : ℕ) : ℝ) ≤ R ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ i, ρ ≤ α i/(8*max 1 (size i : ℝ)) := by
  intro T R ρ
  have caps (i : I) : size i ≤ T := by
    have pos := positive.trans_le (floor i)
    have inverse : 1/α i ≤ 1/η := by
      exact (div_le_div_iff₀ pos positive).mpr (by simpa only [one_mul] using floor i)
    have logcap := Real.log_le_log (by positivity : 0 < 1/α i) inverse
    apply (individual i).trans
    apply Nat.ceil_le_ceil
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left logcap (by positivity)) _) (by positivity)
  have sumcap : (∑ i, size i) ≤ Fintype.card I*T := by
    calc
      _ ≤ ∑ _i : I, T := sum_le_sum (fun i _ => caps i)
      _ = _ := by simp
  have den : 0 < 8*max 1 (T:ℝ) := by positivity
  refine ⟨le_max_left _ _, (by exact_mod_cast sumcap :
    ((∑ i, size i : ℕ) : ℝ) ≤ (Fintype.card I : ℝ)*(T:ℝ)).trans (le_max_right _ _),
    lt_min zero_lt_one (div_pos positive den), min_le_left _ _, ?_⟩
  intro i
  apply (min_le_right (1:ℝ) _).trans
  have deni : 0 < 8*max 1 (size i : ℝ) := by positivity
  apply (div_le_div_iff₀ den deni).mpr
  have denominator : 8*max 1 (size i : ℝ) ≤ 8*max 1 (T:ℝ) :=
    mul_le_mul_of_nonneg_left (max_le_max_left 1 (by exact_mod_cast caps i)) (by positivity)
  exact (mul_le_mul_of_nonneg_left denominator positive.le).trans
    (mul_le_mul_of_nonneg_right (floor i) den.le)

/-- Complete simultaneous Freiman cover with deterministic budgets.
All constants, the lower side power, and the hypothesis on the prime
depend only on η,r, the cardinality of the input family, and C. -/
theorem uniform_original_prime_cover {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    {V : I → Type*} [∀ i, AddCommGroup (V i)]
    (A : I → Finset (ZMod p)) (nonempty : ∀ i, (A i).Nonempty)
    (f : ∀ i, ZMod p → V i) (law : ∀ i, IsAddFreimanHom 6 (A i : Set (ZMod p)) Set.univ (f i))
    {η : ℝ} (positive : 0 < η) (floor : ∀ i, η ≤ density (A i))
    (r : ℕ) (rp : 1 ≤ r) (power : 1 ≤ η*(4:ℝ)^r) :
    let T := uniformFreimanRank η r
    let R := max 1 ((Fintype.card I : ℝ)*(T:ℝ))
    let ρ := min 1 (η/(8*max 1 (T:ℝ)))
    ∀ C : ℕ, 0 < C → (4*C)^2 ≤ p → 64*R*Real.log (64/ρ) ≤ Real.log (p:ℝ) →
      ∃ (q K : ℕ) (slope : ∀ i, V i) (len : Fin (p/K) → ℕ),
        0 < q ∧ (q : ZMod p) ≠ 0 ∧ 0 < K ∧ Real.exp (Real.log (p:ℝ)/(64*R)) ≤ 2*(K:ℝ) ∧
        (∀ b, K ≤ len b ∧ C*(q*len b) ≤ p ∧ b.val*K+len b ≤ p) ∧
        Function.Bijective (fun z : (b : Fin (p/K)) × Fin (len b) =>
          (q : ZMod p)*((z.1.val*K+z.2.val : ℕ) : ZMod p)) ∧
        ∀ i b, ∃ c : V i, ∀ j : Fin (len b),
          let x := (q : ZMod p)*((b.val*K+j.val : ℕ) : ZMod p)
          x ∈ A i → f i x=c+j.val • slope i := by
  intro T R ρ C cp reserve room
  obtain ⟨sets, ranks, cover⟩ := complete_quantitative_prime_freiman_cover A nonempty f law
    (fun _ => r) (fun _ => rp) (fun i => power.trans (mul_le_mul_of_nonneg_right (floor i) (by positivity)))
  obtain ⟨rp', total, positive', one, radius⟩ := uniform_rank_and_radius positive floor
    (fun i => (sets i).card) ranks
  exact cover C R ρ cp reserve rp' total positive' one radius room

end E138Regularity.Higher

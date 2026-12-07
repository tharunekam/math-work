import SharpSigned
import ReferenceRational

/-! Quantitative survivors at the sharp signed Jacobsthal scale. The original
stock and progression inputs are François Brunel's, built on OpenAI's Jacobsthal
sieve. This module retains their cardinality margin when passing to an
arbitrary signed prime support. -/
namespace W388SignedStock
open Filter GainVariable687 Transfert687 SurvieTotale687 JacobsthalExtension687
open BorneProduit687 OAI.Erdos970 Erdos970Dependency.InvariantCostBound
open scoped Asymptotics Topology BigOperators

noncomputable def signedSurvivors (P : Finset ℕ) (N : ℕ) (a : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun i => ∀ p ∈ P, i%p ≠ a p%p

theorem retained_of_lt {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) (below : s < SurplusLibre687.limit) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (a : ℕ → ℕ) (E : Finset ℕ),
      (∀ p ∈ E, x < p ∧ p.Prime) → (E.card:ℝ) ≤ (x:ℝ)/Real.log x →
      C * stockUnit (s/2) x ≤ ((remaining (survivors x (length (s/2) x) a) E a).card:ℝ) := by
  obtain ⟨b,sb,br⟩ := exists_between below
  have bp := hs.trans sb
  let gap := fun e : ℝ => (1-e)^3*b - (1+e)*(s/2)*((2+e)*(1+e)/(1-e))
  have continuous : ContinuousAt gap 0 := by
    dsimp [gap]
    fun_prop (disch := norm_num)
  have gpos : 0 < gap 0 := by dsimp [gap]; linarith
  have eventual : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < 1 ∧ 0 < gap e :=
    ((eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).and
      (continuous.tendsto.eventually (Ioi_mem_nhds gpos))).filter_mono nhdsWithin_le_nhds
  have right : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e, ep, eu, good⟩ := (right.and eventual).exists
  change 0 < e at ep
  change 0 < (1-e)^3*b - (1+e)*(s/2)*((2+e)*(1+e)/(1-e)) at good
  have er : 0 < 1-e := by linarith
  refine ⟨_, div_pos good (by norm_num : (0:ℝ)<2), ?_⟩
  exact W388SharpSigned.retained (κ := 1+e) (d := s/2)
    (by linarith) (show 0 < (2+e)*(1+e)/(1-e) by positivity)
    (by linarith) (by linarith) (sub_pos.mp good)
    (StockAsymptotique687.stock bp er (by linarith)
      (SurplusLibre687.source_of_lt bp br) (by linarith) (by linarith))
    (ProgressionParametree687.uniform_progression_with (θ := e) (η := e)
      ep eu ep (by linarith) (by linarith))

theorem retained_157 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (a : ℕ → ℕ) (E : Finset ℕ),
      (∀ p ∈ E, x < p ∧ p.Prime) → (E.card:ℝ) ≤ (x:ℝ)/Real.log x →
      C * stockUnit ((157/1000:ℝ)/2) x ≤
        ((remaining (survivors x (length ((157/1000:ℝ)/2) x) a) E a).card:ℝ) := by
  apply retained_of_lt (by norm_num) (by norm_num)
  simpa only [SurplusLibre687.limit,CoefficientExact687.coefficient,CoutFerme687.cost] using
    W388ReferenceRational.reference_lower

theorem signed_157 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      (P.card:ℝ) ≤ (x:ℝ)/Real.log x → ∀ a : ℕ → ℕ,
      C * stockUnit ((157/1000:ℝ)/2) x ≤
        ((signedSurvivors P (length ((157/1000:ℝ)/2) x) a).card:ℝ) := by
  classical
  obtain ⟨C,positive,stock⟩ := retained_157
  refine ⟨C,positive,?_⟩
  filter_upwards [stock] with x bound
  intro P primes size a
  let N := length ((157/1000:ℝ)/2) x
  let E := P \ x.primesLE
  have large : ∀ p ∈ E, x < p ∧ p.Prime := by
    intro p hp
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hp
    exact ⟨lt_of_not_ge (fun h => out (Nat.mem_primesLE.mpr ⟨h,primes p mem⟩)),primes p mem⟩
  have small : (E.card:ℝ) ≤ P.card := by
    exact_mod_cast Finset.card_le_card (show E ⊆ P from Finset.sdiff_subset)
  have subset : remaining (survivors x N a) E a ⊆ signedSurvivors P N a := by
    intro i hi
    obtain ⟨older,extra⟩ := Finset.mem_filter.mp hi
    obtain ⟨interval,old⟩ := Finset.mem_filter.mp older
    apply Finset.mem_filter.mpr
    refine ⟨interval,?_⟩
    intro p hp
    by_cases h : p ∈ x.primesLE
    · exact old p h
    · exact extra p (Finset.mem_sdiff.mpr ⟨hp,h⟩)
  exact (bound a E large (small.trans size)).trans
    (by exact_mod_cast Finset.card_le_card subset)

theorem primorial_157 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ a : ℕ → ℕ,
      C * stockUnit ((157/1000:ℝ)/2) x ≤
        ((survivors x (length ((157/1000:ℝ)/2) x) a).card:ℝ) := by
  classical
  obtain ⟨C,hC,stock⟩ := retained_157
  refine ⟨C,hC,?_⟩
  filter_upwards [stock,eventually_ge_atTop (1:ℕ)] with x bound hx
  intro a
  have nonneg : 0 ≤ (x:ℝ)/Real.log x :=
    div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hx))
  have empty : ((∅ : Finset ℕ).card:ℝ) ≤ (x:ℝ)/Real.log x := by simpa using nonneg
  simpa [remaining] using bound a ∅ (by simp) empty

#print axioms retained_of_lt
#print axioms retained_157
#print axioms signed_157
#print axioms primorial_157
end W388SignedStock

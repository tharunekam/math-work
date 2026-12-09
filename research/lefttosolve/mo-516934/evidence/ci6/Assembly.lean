import Statement
import ChainPSD
import HadamardObstruction
import RepeatedChains

/-!
An explicit unconditional counterexample to the divisibility-chain criterion.
The finite arithmetic assertions below are checked by Lean's kernel with
`decide`; neither primality or external numerical certificates are assumed.
-/

namespace MO516934

open scoped BigOperators

private def p : Fin 8 → ℕ := ![1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049]
private def q : Fin 8 → ℕ := ![1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097]
private def code (e : Fin 8 × Fin 8) : ℕ := p e.1 * q e.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem code_injective : Function.Injective code := by decide

set_option maxRecDepth 10000 in
private theorem code_band : ∀ e, 1000000 ≤ code e ∧ code e < 2 * 1000000 := by
  decide

private theorem code_ne_one (e : Fin 8 × Fin 8) : code e ≠ 1 := by
  have h := (code_band e).1
  omega

noncomputable def counterexampleCoefficient (n : ℕ) : ℝ := by
  classical
  exact if n = 1 then 1 else
    if h : ∃ e, code e = n then walsh h.choose.1 h.choose.2 / 2 else 0

theorem coefficient_one : counterexampleCoefficient 1 = 1 := by
  simp [counterexampleCoefficient]

private theorem coefficient_code (e : Fin 8 × Fin 8) :
    counterexampleCoefficient (code e) = walsh e.1 e.2 / 2 := by
  classical
  have h : ∃ f, code f = code e := ⟨e, rfl⟩
  have he : h.choose = e := code_injective h.choose_spec
  simp only [counterexampleCoefficient, if_neg (code_ne_one e), dif_pos h, he]

theorem coefficient_abs (n : ℕ) (hn : n ≠ 1) :
    |counterexampleCoefficient n| ≤ 1 / 2 := by
  classical
  unfold counterexampleCoefficient
  simp only [if_neg hn]
  split_ifs with h
  · rw [abs_div, abs_walsh]
    norm_num
  · norm_num

theorem coefficient_support (n : ℕ) (hn : n ≠ 1)
    (h : counterexampleCoefficient n ≠ 0) :
    1000000 ≤ n ∧ n < 2 * 1000000 := by
  classical
  by_cases he : ∃ e, code e = n
  · simpa only [he.choose_spec] using code_band he.choose
  · simp [counterexampleCoefficient, hn, he] at h

theorem coefficient_chainPSD : DivisibilityChainPSD counterexampleCoefficient := by
  exact chainPSD_of_band counterexampleCoefficient 1000000 (by decide)
    coefficient_one coefficient_abs coefficient_support

private def common : ℕ := 1234384785740842318568899
private def embedding : Vertex → ℕ :=
  Sum.elim (fun i => common / p i) (fun j => common * q j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem embedding_positive : ∀ v, 0 < embedding v := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem embedding_divides :
    ∀ i j, embedding (.inl i) ∣ embedding (.inr j) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem embedding_ratio :
    ∀ i j, embedding (.inr j) / embedding (.inl i) = code (i, j) := by decide

theorem coefficient_noExtension : ¬HasCovarianceExtension counterexampleCoefficient := by
  classical
  rintro ⟨K, hsymm, hdiag, hcross, hpsd⟩
  apply noCompletion (fun u v => K (embedding u) (embedding v))
  · intro u v
    exact hsymm _ _ (embedding_positive u) (embedding_positive v)
  · intro u
    exact hdiag _ (embedding_positive u)
  · intro i j
    rw [hcross _ _ (embedding_positive (.inl i)) (embedding_positive (.inr j))
      (embedding_divides i j), embedding_ratio i j, coefficient_code]
  · intro w
    exact hpsd Vertex embedding embedding_positive w

/-- All chain covariance tests pass, while a full covariance extension is impossible. -/
theorem chainSufficiencyFalse : ChainSufficiencyFalse := by
  exact ⟨counterexampleCoefficient, coefficient_one,
    coefficient_chainPSD, coefficient_noExtension⟩

/-- The source chain condition holds even with repetitions, but no full
covariance matrix exists. There are no additional mathematical hypotheses. -/
theorem fullCounterexample : FullChainSufficiencyFalse := by
  refine ⟨counterexampleCoefficient, coefficient_one, ?_, coefficient_noExtension⟩
  exact chainPSD_with_repetitions coefficient_chainPSD

end MO516934

import W69Padded
import W69GrammarNormalize
import W69CNFDensity

/-! # The critical Sidon conjecture for every context-free canonical digit language -/

namespace W69ContextFree

open Filter Topology W69CNF W69Padded

/-- Canonical most-significant-first representations of the positive members of a set. -/
def digitsOf (b : ℕ) (hb : 2 ≤ b) (A : Set ℕ) : Language (Fin b) :=
  {w | ∃ x ∈ A, 0 < x ∧ w = canonical b hb x}

private theorem positive_word {b : ℕ} (hb : 2 ≤ b) {x : ℕ} (hx : 0 < x) :
    canonical b hb x ≠ [] := by
  intro hw
  have hl := canonical_length b hb x
  rw [hw] at hl
  have hlen : (Nat.digits b x).length = 0 := hl.symm
  exact hx.ne' (Nat.digits_eq_nil_iff_eq_zero.mp (List.length_eq_zero_iff.mp hlen))

/-- A single quantitative theorem covers Mathlib grammars with arbitrary right-hand sides,
including empty and unit productions. It also gives convergence at all integer arguments. -/
theorem canonical_context_free_sidon {b : ℕ} (hb : 2 ≤ b) {A : Set ℕ}
    (hs : IsSidon A) (hlang : (digitsOf b hb A).IsContextFree) :
    (∃ K : ℕ, ∀ n : ℕ, (A ∩ Set.Icc 1 (b^n-1)).ncard ≤ K*(n+1)^3) ∧
    Tendsto (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ Set.Icc 1 x).ncard / (x : ℝ) ^ (1/2 : ℝ) *
        Real.log x ^ (1/2 : ℝ))) atTop (𝓝 0) := by
  classical
  obtain ⟨g,hg⟩ := hlang
  let G := W69GrammarNormalize.normalized g
  have recog (w : List (Fin b)) : Generates G G.start w ↔
      ∃ x ∈ A, 0 < x ∧ w = canonical b hb x := by
    by_cases he : w = []
    · subst w
      constructor
      · intro h
        exact (Nat.lt_irrefl 0 (W69CNF.positive_length h)).elim
      · rintro ⟨x,_,hx,h⟩
        exact (positive_word hb hx h.symm).elim
    · change Generates G G.start w ↔ w ∈ digitsOf b hb A
      rw [← hg]
      exact W69GrammarNormalize.generates_iff_mem g w he
  obtain ⟨P,hP⟩ := exists_padded hb G A recog
  refine ⟨?_, critical_tendsto_of_padded_grammar hb P A hs hP⟩
  let q := Fintype.card (W69GrammarNormalize.State g ⊕ Bool)
  refine ⟨1+q*b+q^3, fun n => ?_⟩
  rw [← hP n]
  have hp : IsSidon (values P n) := by
    rw [hP n]
    exact Set.IsSidon.subset hs Set.inter_subset_left
  apply (cardinal_bound P n hp).2.trans
  change 1+q*b*(n+1)+q^3*(n+1)^3 ≤ (1+q*b+q^3)*(n+1)^3
  have ho : 1 ≤ (n+1)^3 := Nat.succ_le_of_lt (by positivity)
  have hn : n+1 ≤ (n+1)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 1 ≤ 3)
  nlinarith only [ho,Nat.mul_le_mul_left (q*b) hn]

end W69ContextFree

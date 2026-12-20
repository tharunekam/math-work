import SampledDifferenceDeletion

/-! A sharper square-size finite extension of two Sidon blocks in separated sum bands.
For a lower block of size `m` and target `s²`, an upper block of size at least
`⌈3ms/2⌉` suffices. Sampling handles the small-target regime. When `m ≤ 2s`,
deleting at most one endpoint per lower difference is sufficient. -/

namespace DenseSidon.Blocks

open DenseSidon.Greedy

private theorem twice_pairs (n : ℕ) : 2 * n.choose 2 = n * (n-1) := by
  calc
    2 * n.choose 2 = (n * (n-1)) / 2 * 2 := by rw [Nat.choose_two_right, Nat.mul_comm 2]
    _ = n * (n-1) := Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd

/-- The exact pair budget permits a sample of twice the desired size whenever that sample
fits. The size hypothesis accommodates every positive integer target, including rounding. -/
theorem three_halves_pair_budget {m n s : ℕ} (pos : 1 ≤ s)
    (sm : s ≤ m) (space : 3*(m*s) ≤ 2*n) :
    m.choose 2 * (2*(s*s)).choose 2 ≤ (s*s) * n.choose 2 := by
  have mp : 1 ≤ m := pos.trans sm
  have prodpos : 1 ≤ m*s := by simpa using Nat.mul_le_mul mp pos
  have np : 1 ≤ n := by omega
  have restore : (m-1)*s + s = m*s := by
    calc
      (m-1)*s + s = (m-1+1)*s := by ring
      _ = m*s := by rw [Nat.sub_add_cancel mp]
  have nj : n-1+1 = n := Nat.sub_add_cancel np
  have space' : 3*((m-1)*s) ≤ 2*(n-1) := by omega
  have budget : 8 * (2*m.choose 2*(s*s)) ≤ 8*n.choose 2 := calc
    8 * (2*m.choose 2*(s*s)) = 8 * ((m*s)*((m-1)*s)) := by rw [twice_pairs]; ring
    _ ≤ 9 * ((m*s)*((m-1)*s)) := Nat.mul_le_mul_right _ (by decide)
    _ = (3*(m*s)) * (3*((m-1)*s)) := by ring
    _ ≤ (2*n) * (2*(n-1)) := Nat.mul_le_mul space space'
    _ = 4*(n*(n-1)) := by ring
    _ = 8*n.choose 2 := by rw [← twice_pairs]; ring
  have nb : 2*m.choose 2*(s*s) ≤ n.choose 2 := by omega
  let k := 2*(s*s)
  have ku : 2*k.choose 2 ≤ k*k := by
    rw [twice_pairs]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have ke : k*k = 2*(2*(s*s)*(s*s)) := by dsimp [k]; ring
  have kc : k.choose 2 ≤ 2*(s*s)*(s*s) := by omega
  change m.choose 2 * k.choose 2 ≤ (s*s) * n.choose 2
  calc
    _ ≤ m.choose 2 * (2*(s*s)*(s*s)) := Nat.mul_le_mul_left _ kc
    _ = (s*s) * (2*m.choose 2*(s*s)) := by ring
    _ ≤ (s*s) * n.choose 2 := Nat.mul_le_mul_left _ nb

/-- Pack at least `s²` points into the upper block and preserve every lower point.
This improves the earlier `4ms+1` hypothesis to the integral inequality `3ms ≤ 2n`. -/
theorem glue_square_three_halves (P Q : Finset ℕ) {lo hi lo' hi' s : ℕ}
    (ps : Sidon (fun x => x ∈ P)) (qs : Sidon (fun x => x ∈ Q))
    (old : ∀ a ∈ P, lo ≤ a ∧ a ≤ hi) (new : ∀ a ∈ Q, lo' ≤ a ∧ a ≤ hi')
    (firstGap : hi+hi < lo+lo') (secondGap : hi+hi' < lo'+lo')
    (pos : 1 ≤ s) (sm : s ≤ P.card) (space : 3*(P.card*s) ≤ 2*Q.card) :
    ∃ R : Finset ℕ, R ⊆ Q ∧ s*s ≤ R.card ∧ Sidon (fun x => x ∈ P ∨ x ∈ R) := by
  by_cases small : 2*s ≤ P.card
  · have pos' : 1 ≤ s*s := by simpa using Nat.mul_le_mul pos pos
    have kfit : 2*(s*s) ≤ Q.card := calc
      _ = (2*s)*s := by ring
      _ ≤ P.card*s := Nat.mul_le_mul_right _ small
      _ ≤ Q.card := by omega
    obtain ⟨R, sub, kept, rs⟩ := glue_after_sampling_differences P Q ps qs old new
      firstGap secondGap (show 2 ≤ 2*(s*s) by omega) kfit
      (three_halves_pair_budget pos sm space)
    exact ⟨R, sub, by omega, rs⟩
  · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le sm
    have av : a ≤ s := by omega
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le av
    have bound : P.card*P.card + 2*(s*s) ≤ 3*(P.card*s) := by
      rw [ha, hb]
      nlinarith [Nat.zero_le (a*b)]
    have cap : 2*P.card.choose 2 ≤ P.card*P.card := by
      rw [twice_pairs]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    obtain ⟨R, sub, kept, rs⟩ := glue_after_pruning_differences P Q ps qs old new
      firstGap secondGap
    exact ⟨R, sub, by omega, rs⟩

end DenseSidon.Blocks

#print axioms DenseSidon.Blocks.three_halves_pair_budget
#print axioms DenseSidon.Blocks.glue_square_three_halves

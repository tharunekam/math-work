import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace DenseSidon.Blocks

/-- Positive integers in the `i`-th block of width `W`. -/
def block (A : Finset ℕ) (W i : ℕ) : Finset ℕ :=
  A.filter (fun x => (x - 1) / W = i)

/-- Odd labels record increasing pairs and even labels record decreasing pairs.
Sidonicity makes the nonzero signed differences unique. -/
private theorem bounded_pairs (A : Finset ℕ) (hs : IsSidon (A : Set ℕ))
    (U : Finset (ℕ × ℕ)) (D : ℕ)
    (hU : ∀ q ∈ U, q.1 ∈ A ∧ q.2 ∈ A ∧ q.1 ≠ q.2 ∧
      q.1 ≤ q.2 + D ∧ q.2 ≤ q.1 + D) : U.card ≤ 2 * D := by
  let code (q : ℕ × ℕ) : ℕ :=
    if q.1 < q.2 then 2 * (q.2 - q.1) - 1 else 2 * (q.1 - q.2)
  have bound : U.card ≤ (Finset.Icc 1 (2 * D)).card := by
    apply Finset.card_le_card_of_injOn code
    · intro q hq
      obtain ⟨_, _, hne, ha, hb⟩ := hU q hq
      apply Finset.mem_Icc.mpr
      dsimp only [code]
      split_ifs <;> constructor <;> omega
    · intro x hx y hy he
      obtain ⟨hxa, hxb, hxne, _, _⟩ := hU x hx
      obtain ⟨hya, hyb, hyne, _, _⟩ := hU y hy
      have cross : x.1 + y.2 = y.1 + x.2 := by
        dsimp only [code] at he
        split_ifs at he <;> omega
      rcases hs _ hxa _ hya _ hyb _ hxb cross with good | bad
      · exact Prod.ext good.1 good.2.symm
      · exact (hxne bad.1).elim
  simpa using bound

/-- The entire distinct-difference estimate also supplies the elementary
global cardinality bound used when summing the linear terms. -/
theorem card_le_twice_width (W : ℕ) (hW : 0 < W) (A : Finset ℕ)
    (support : A ⊆ Finset.Icc 1 (W ^ 2)) (hs : IsSidon (A : Set ℕ)) :
    A.card ≤ 2 * W := by
  have pairs := bounded_pairs A hs A.offDiag (W ^ 2 - 1) (by
    intro q hq
    obtain ⟨ha, hb, hn⟩ := Finset.mem_offDiag.mp hq
    have aa := Finset.mem_Icc.mp (support ha)
    have bb := Finset.mem_Icc.mp (support hb)
    exact ⟨ha, hb, hn, by omega, by omega⟩)
  rw [Finset.offDiag_card] at pairs
  have hcount : A.card * (A.card - 1) ≤ 2 * (W ^ 2 - 1) := by
    simpa only [Nat.mul_sub_left_distrib, Nat.mul_one] using pairs
  by_contra! h
  have lo : (2 * W + 1) * (2 * W) ≤ A.card * (A.card - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hi : (2 * W + 1) * (2 * W) ≤ 2 * W ^ 2 :=
    lo.trans (hcount.trans (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)))
  nlinarith [Nat.zero_le (W * W)]

/-- The disjoint counts of the W consecutive width-W blocks. The squared
estimate counts ordered non-diagonal pairs once across all blocks. -/
theorem block_moments (W : ℕ) (A : Finset ℕ)
    (support : A ⊆ Finset.Icc 1 (W ^ 2)) (hs : IsSidon (A : Set ℕ)) :
    (∑ i ∈ Finset.range W, (block A W i).card) = A.card ∧
    (∑ i ∈ Finset.range W, (block A W i).card * ((block A W i).card - 1)) ≤
      2 * (W - 1) ∧
    (∑ i ∈ Finset.range W, (block A W i).card ^ 2) ≤ 4 * W := by
  by_cases hW : 0 < W
  · let B := block A W
    have mem {x i : ℕ} : x ∈ B i ↔ x ∈ A ∧ (x - 1) / W = i := Finset.mem_filter
    have separate : ((Finset.range W : Finset ℕ) : Set ℕ).PairwiseDisjoint B := by
      intro i _ j _ h
      apply Finset.disjoint_left.mpr
      intro x hi hj
      exact h ((mem.mp hi).2.symm.trans (mem.mp hj).2)
    have cover : (Finset.range W).biUnion B = A := by
      apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
        exact (mem.mp hi).1
      · intro x hx
        have hp := Finset.mem_Icc.mp (support hx)
        have less : x - 1 < W * W := by
          rw [← pow_two]
          omega
        exact Finset.mem_biUnion.mpr ⟨(x - 1) / W,
          Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hW).mpr less), mem.mpr ⟨hx, rfl⟩⟩
    have total : (∑ i ∈ Finset.range W, (B i).card) = A.card := by
      rw [← Finset.card_biUnion separate, cover]
    have psep : ((Finset.range W : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun i => (B i).offDiag) := by
      intro i _ j _ h
      apply Finset.disjoint_left.mpr
      intro q qi qj
      exact h ((mem.mp (Finset.mem_offDiag.mp qi).1).2.symm.trans
        (mem.mp (Finset.mem_offDiag.mp qj).1).2)
    let U := (Finset.range W).biUnion (fun i => (B i).offDiag)
    have diffs : U.card ≤ 2 * (W - 1) := by
      apply bounded_pairs A hs
      intro q hq
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨qa, qb, ne⟩ := Finset.mem_offDiag.mp hi
      obtain ⟨ha, da⟩ := mem.mp qa
      obtain ⟨hb, db⟩ := mem.mp qb
      have pa := (Finset.mem_Icc.mp (support ha)).1
      have pb := (Finset.mem_Icc.mp (support hb)).1
      have ea := Nat.mod_add_div (q.1 - 1) W
      have eb := Nat.mod_add_div (q.2 - 1) W
      rw [da] at ea
      rw [db] at eb
      have ra := Nat.mod_lt (q.1 - 1) hW
      have rb := Nat.mod_lt (q.2 - 1) hW
      exact ⟨ha, hb, ne, by omega, by omega⟩
    have factorial : (∑ i ∈ Finset.range W, (B i).card * ((B i).card - 1)) ≤
        2 * (W - 1) := by
      change ((Finset.range W).biUnion (fun i => (B i).offDiag)).card ≤ _ at diffs
      rw [Finset.card_biUnion psep] at diffs
      simpa only [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one] using diffs
    have square (n : ℕ) : n ^ 2 = n * (n - 1) + n := by
      cases n with
      | zero => rfl
      | succ m => simp only [Nat.succ_sub_one, pow_two, Nat.mul_succ]
    have size := card_le_twice_width W hW A support hs
    refine ⟨total, factorial, ?_⟩
    change (∑ i ∈ Finset.range W, (B i).card ^ 2) ≤ 4 * W
    simp_rw [square]
    rw [Finset.sum_add_distrib, total]
    omega
  · have zero : W = 0 := by omega
    subst W
    have empty : A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have out := Finset.mem_Icc.mp (support hx)
      change 1 ≤ x ∧ x ≤ 0 at out
      omega
    simp [empty]

end DenseSidon.Blocks

#print axioms DenseSidon.Blocks.card_le_twice_width
#print axioms DenseSidon.Blocks.block_moments

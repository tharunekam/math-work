import LinkRankTransport

/-! Every retained-direction link has a minimizing suffix order. -/

open Finset SimpleGraph
open scoped BigOperators Classical
open OMA.R_Erdos86_erdos_86_R2

noncomputable section

namespace MathFleet.W58.LinkRankTransport

private def upperCode (n d : ℕ) (hd : d ≤ n) :
    {i : Fin n // n-d ≤ i.val} ≃ Fin d where
  toFun i := ⟨i.val.val-(n-d), by have := i.val.isLt; have := i.property; omega⟩
  invFun i := ⟨⟨n-d+i.val, by have := i.isLt; omega⟩,
    by change n-d ≤ n-d+i.val; omega⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    change n-d+(i.val.val-(n-d)) = i.val.val
    have := i.property
    omega
  right_inv i := by
    apply Fin.ext
    change n-d+i.val-(n-d) = i.val
    omega

private def lowerCode (n d : ℕ) :
    {i : Fin n // ¬ n-d ≤ i.val} ≃ Fin (n-d) where
  toFun i := ⟨i.val.val, Nat.lt_of_not_ge i.property⟩
  invFun i := ⟨⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩, Nat.not_le_of_lt i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem suffix_exists {n : ℕ} (G : SimpleGraph (Cube n)) (x : Cube n) :
    ∃ r : Fin n ≃ Fin n, Suffix G x r := by
  classical
  let s := axes G x
  let d := degree G x
  let p (i : Fin n) := i ∈ s
  let q (i : Fin n) := n-d ≤ i.val
  have hcard : Fintype.card {i : Fin n // ¬ p i} = n-d := by
    rw [Fintype.card_subtype_compl]
    change Fintype.card (Fin n) - Fintype.card s = n-s.card
    rw [Fintype.card_fin, Fintype.card_coe]
  let yes : {i // p i} ≃ {i // q i} :=
    s.equivFin.trans (upperCode n d (degree_le G x)).symm
  let no : {i // ¬p i} ≃ {i // ¬q i} :=
    (Fintype.equivFinOfCardEq hcard).trans (lowerCode n d).symm
  let r := (Equiv.sumCompl p).symm.trans ((Equiv.sumCongr yes no).trans (Equiv.sumCompl q))
  have hyes (z : {i // p i}) : r z.val = (yes z).val := by
    change Equiv.sumCompl q ((Equiv.sumCongr yes no) ((Equiv.sumCompl p).symm z.val)) = _
    rw [Equiv.sumCompl_symm_apply_pos]
    rfl
  have hno (z : {i // ¬p i}) : r z.val = (no z).val := by
    change Equiv.sumCompl q ((Equiv.sumCongr yes no) ((Equiv.sumCompl p).symm z.val)) = _
    rw [Equiv.sumCompl_symm_apply_neg]
    rfl
  refine ⟨r, ?_⟩
  intro i
  change p i ↔ q (r i)
  by_cases hi : p i
  · apply iff_of_true hi
    rw [hyes ⟨i, hi⟩]
    exact (yes ⟨i, hi⟩).property
  · apply iff_of_false hi
    rw [hno ⟨i, hi⟩]
    exact (no ⟨i, hi⟩).property

private theorem some_count {n : ℕ} (G : SimpleGraph (Cube n)) (x : Cube n) :
    ∃ k : ℕ, ∃ r : Fin n ≃ Fin n, Suffix G x r ∧ feedback G x r = k := by
  obtain ⟨r, hr⟩ := suffix_exists G x
  exact ⟨_, r, hr, rfl⟩

def minFeedback {n : ℕ} (G : SimpleGraph (Cube n)) (x : Cube n) : ℕ :=
  Nat.find (some_count G x)

theorem minimum_attained {n : ℕ} (G : SimpleGraph (Cube n)) (x : Cube n) :
    ∃ r : Fin n ≃ Fin n, Suffix G x r ∧ feedback G x r = minFeedback G x :=
  Nat.find_spec (some_count G x)

theorem minimum_le {n : ℕ} (G : SimpleGraph (Cube n)) (x : Cube n) (r : Fin n ≃ Fin n)
    (hr : Suffix G x r) : minFeedback G x ≤ feedback G x r :=
  Nat.find_min' (some_count G x) ⟨r, hr, rfl⟩

/-- Every cube subgraph satisfies this bound on its edge count. Square-freeness
ensures that each pair of directions contributes at most one of its two arcs. -/
theorem edge_bound_min {n : ℕ} (G : SimpleGraph (Cube n)) (hG : G ≤ hypercube n)
    (φ : ℕ → ℝ) (Λ C : ℝ) (hφ : Monotone φ) (hstep : ∀ t, φ (t+1) ≤ φ t+Λ)
    (hdual : ∀ d ≤ n, (d : ℝ) - (d : ℝ)*φ d + tail n d φ ≤ C) :
    2*(G.edgeSet.ncard : ℝ) ≤ (2:ℝ)^n*C + Λ*∑ x : Cube n, (minFeedback G x : ℝ) := by
  choose r hr hmin using fun x => minimum_attained G x
  simpa only [hmin] using edge_bound G hG r hr φ Λ C hφ hstep hdual

#print axioms suffix_exists
#print axioms minimum_attained
#print axioms edge_bound_min

end MathFleet.W58.LinkRankTransport

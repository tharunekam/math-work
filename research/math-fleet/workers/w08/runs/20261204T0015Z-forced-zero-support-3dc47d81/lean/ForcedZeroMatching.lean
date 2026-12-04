import ShiftAverage

/-!
# A sharp deterministic inequality for a matching with a forced zero

For a nonnegative rectangular array with a zero in its first row and
column, the minimum cost of a matching of size `k` is at most
`(k - 1) / (m * (n - 1))` times the total cost, when `2 ≤ k ≤ n ≤ m`.
The term at the forced zero contributes zero to this total.

The finite averaging argument uses two matchings. The first includes
the forced zero. The second exchanges the first two column assignments
of the first matching. Translating the positive row and column indices
independently enumerates each of the two families.
-/

noncomputable section

open scoped BigOperators

namespace ForcedZeroMatching

/-- An ordered matching uses each row and each column at most once. -/
abbrev Matching (k m n : ℕ) := (Fin k ↪ Fin m) × (Fin k ↪ Fin n)

/-- The total edge cost of an ordered matching. -/
def cost {k m n : ℕ} (w : Fin m → Fin n → ℝ) (P : Matching k m n) : ℝ :=
  ∑ i, w (P.1 i) (P.2 i)

/-- The infimum of the finitely many possible matching costs. -/
def minimum (k : ℕ) {m n : ℕ} (w : Fin m → Fin n → ℝ) : ℝ :=
  sInf (Set.range (cost (k := k) w))

theorem minimum_le_cost {k m n : ℕ} (w : Fin m → Fin n → ℝ)
    (P : Matching k m n) : minimum k w ≤ cost w P :=
  csInf_le (Set.finite_range (cost (k := k) w)).bddBelow ⟨P, rfl⟩

private def includeIndex {L M : ℕ} (h : L ≤ M) (i : Fin L) : Fin M :=
  ⟨i.val, lt_of_lt_of_le i.isLt h⟩

private def axisFn {L M : ℕ} [NeZero M] (h : L ≤ M) (a : Fin M) :
    Fin (L + 1) → Fin (M + 1) :=
  Fin.cases 0 (fun i => (a + includeIndex h i).succ)

private def axis {L M : ℕ} [NeZero M] (h : L ≤ M) (a : Fin M) :
    Fin (L + 1) ↪ Fin (M + 1) where
  toFun := axisFn h a
  inj' := by
    intro x y
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => exact fun _ => rfl
      | succ v =>
        intro e
        have he : (0 : Fin (M + 1)) = (a + includeIndex h v).succ := by
          simpa only [axisFn, Fin.cases_zero, Fin.cases_succ] using e
        have bad := congrArg (fun i : Fin (M + 1) => i.val) he
        change 0 = (a + includeIndex h v).val + 1 at bad
        exact (Nat.succ_ne_zero _ bad.symm).elim
    | succ u =>
      cases y using Fin.cases with
      | zero => simp [axisFn]
      | succ v =>
        intro e
        have he : a + includeIndex h u = a + includeIndex h v := by
          simpa [axisFn] using e
        have hi : includeIndex h u = includeIndex h v := add_left_cancel he
        have huv : u = v := Fin.ext (congrArg (fun i : Fin M => i.val) hi)
        exact congrArg Fin.succ huv

@[simp] private theorem axis_zero {L M : ℕ} [NeZero M] (h : L ≤ M) (a : Fin M) :
    axis h a 0 = 0 := by
  change axisFn h a 0 = 0
  simp only [axisFn, Fin.cases_zero]

@[simp] private theorem axis_succ {L M : ℕ} [NeZero M] (h : L ≤ M) (a : Fin M)
    (i : Fin L) : axis h a i.succ = (a + includeIndex h i).succ := by
  change axisFn h a i.succ = (a + includeIndex h i).succ
  simp only [axisFn, Fin.cases_succ]

private def swapFn (T : ℕ) : Fin (T + 2) → Fin (T + 2) :=
  Fin.cases (Fin.succ 0) (Fin.cases 0 (fun i => i.succ.succ))

private def swapSlots (T : ℕ) : Fin (T + 2) ↪ Fin (T + 2) where
  toFun := swapFn T
  inj' := by
    have h : Function.Involutive (swapFn T) := by
      intro x
      cases x using Fin.cases with
      | zero => simp only [swapFn, Fin.cases_zero, Fin.cases_succ]
      | succ y => cases y using Fin.cases <;> simp only [swapFn, Fin.cases_zero, Fin.cases_succ]
    exact h.injective

@[simp] private theorem swapSlots_zero (T : ℕ) : swapSlots T 0 = (0 : Fin (T+1)).succ := by
  change swapFn T 0 = _
  simp only [swapFn, Fin.cases_zero]

@[simp] private theorem swapSlots_one (T : ℕ) : swapSlots T (0 : Fin (T+1)).succ = 0 := by
  change swapFn T (0 : Fin (T+1)).succ = 0
  simp only [swapFn, Fin.cases_zero, Fin.cases_succ]

@[simp] private theorem swapSlots_tail (T : ℕ) (i : Fin T) :
    swapSlots T i.succ.succ = i.succ.succ := by
  change swapFn T i.succ.succ = i.succ.succ
  simp only [swapFn, Fin.cases_succ]

/-- Summing the translated cost for several template edges counts the
entire positive rectangle once per edge. -/
private theorem diagonalAverage {I : Type*} [Fintype I] {M N : ℕ} [NeZero M] [NeZero N]
    (w : Fin M → Fin N → ℝ) (r : I → Fin M) (c : I → Fin N) :
    (∑ a : Fin M, ∑ b : Fin N, ∑ i : I, w (a + r i) (b + c i)) =
      (Fintype.card I : ℝ) * (∑ a : Fin M, ∑ b : Fin N, w a b) := by
  classical
  calc
    _ = ∑ a : Fin M, ∑ i : I, ∑ b : Fin N, w (a + r i) (b + c i) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ i : I, ∑ a : Fin M, ∑ b : Fin N, w (a + r i) (b + c i) := Finset.sum_comm
    _ = ∑ _i : I, ∑ a : Fin M, ∑ b : Fin N, w a b :=
      Finset.sum_congr rfl (fun i _ => shiftAverage w (r i) (c i))
    _ = _ := by simp [nsmul_eq_mul]

private theorem minimum_le_succ {T M N : ℕ} [NeZero M] [NeZero N]
    (hTN : T + 1 ≤ N) (hNM : N ≤ M) (w : Fin (M + 1) → Fin (N + 1) → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hz : w 0 0 = 0) :
    minimum (T + 2) w ≤
      (((T : ℝ) + 1) / (((M : ℝ) + 1) * N)) * (∑ i, ∑ j, w i j) := by
  classical
  let r : Fin (T + 1) → Fin M := includeIndex (hTN.trans hNM)
  let c : Fin (T + 1) → Fin N := includeIndex hTN
  let d (i : Fin M) (j : Fin N) := w i.succ j.succ
  let D := ∑ i : Fin M, ∑ j : Fin N, d i j
  let U := ∑ j : Fin N, w 0 j.succ
  let V := ∑ i : Fin M, w i.succ 0
  let C := minimum (T + 2) w
  have htotal : (∑ i, ∑ j, w i j) = D + U + V := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, hz, zero_add, Finset.sum_add_distrib, D, U, V, d]
    ring
  have aCost (a : Fin M) (b : Fin N) :
      C ≤ ∑ i : Fin (T + 1), d (a + r i) (b + c i) := by
    let P : Matching (T + 2) (M + 1) (N + 1) :=
      (axis (hTN.trans hNM) a, axis hTN b)
    have e : cost w P = ∑ i : Fin (T + 1), d (a + r i) (b + c i) := by
      unfold cost
      rw [Fin.sum_univ_succ]
      simp [P, r, c, d, hz]
    exact (minimum_le_cost w P).trans_eq e
  have bCost (a : Fin M) (b : Fin N) :
      C ≤ w 0 (b + c 0).succ + w (a + r 0).succ 0 +
        ∑ i : Fin T, d (a + r i.succ) (b + c i.succ) := by
    let P : Matching (T + 2) (M + 1) (N + 1) :=
      (axis (hTN.trans hNM) a, (swapSlots T).trans (axis hTN b))
    have e : cost w P = w 0 (b + c 0).succ + w (a + r 0).succ 0 +
        ∑ i : Fin T, d (a + r i.succ) (b + c i.succ) := by
      change (∑ i : Fin (T + 2),
        w (axis (hTN.trans hNM) a i) (axis hTN b (swapSlots T i))) = _
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [axis_zero, axis_succ, swapSlots_zero, swapSlots_one, swapSlots_tail,
        r, c, d, add_assoc]
    exact (minimum_le_cost w P).trans_eq e
  have sumC : (∑ _a : Fin M, ∑ _b : Fin N, C) = (M : ℝ) * N * C := by
    simp [nsmul_eq_mul, mul_assoc]
  have hA : (M : ℝ) * N * C ≤ ((T : ℝ) + 1) * D := by
    have e := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M)))
      (fun a _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) (fun b _ => aCost a b))
    rw [sumC, diagonalAverage] at e
    simpa [D] using e
  have sumU :
      (∑ _a : Fin M, ∑ b : Fin N, w 0 (b + c 0).succ) = (M : ℝ) * U := by
    calc
      _ = ∑ _a : Fin M, U :=
        Finset.sum_congr rfl (fun _ _ => shiftSum (fun j => w 0 j.succ) (c 0))
      _ = _ := by simp [nsmul_eq_mul]
  have sumV :
      (∑ a : Fin M, ∑ _b : Fin N, w (a + r 0).succ 0) = (N : ℝ) * V := by
    calc
      _ = ∑ a : Fin M, (N : ℝ) * w (a + r 0).succ 0 := by simp [nsmul_eq_mul]
      _ = (N : ℝ) * (∑ a : Fin M, w (a + r 0).succ 0) := by rw [Finset.mul_sum]
      _ = _ := congrArg (fun x : ℝ => (N : ℝ) * x)
        (shiftSum (fun i => w i.succ 0) (r 0))
  have hB : (M : ℝ) * N * C ≤ (M : ℝ) * U + (N : ℝ) * V + (T : ℝ) * D := by
    have e := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M)))
      (fun a _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) (fun b _ => bCost a b))
    simp only [Finset.sum_add_distrib] at e
    rw [sumC, sumU, sumV, diagonalAverage] at e
    simpa [D] using e
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hMT : (T : ℝ) ≤ M := by exact_mod_cast (show T ≤ M by omega)
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hV : 0 ≤ V := Finset.sum_nonneg (fun i _ => hw i.succ 0)
  have hT : (0 : ℝ) ≤ (T : ℝ) + 1 := by positivity
  have hweighted :
      (M : ℝ) * (C * (((M : ℝ) + 1) * N)) ≤
        (M : ℝ) * (((T : ℝ) + 1) * (D + U + V)) := by
    nlinarith only [
      mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hMT),
      mul_le_mul_of_nonneg_left hB hT,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNM' hV) hT]
  have hc := (mul_le_mul_iff_right₀ hM).mp hweighted
  have hden : (0 : ℝ) < ((M : ℝ) + 1) * N := mul_pos (by positivity) hN
  rw [htotal, div_mul_eq_mul_div]
  exact (le_div_iff₀ hden).mpr hc

/-- For a nonnegative `m × n` array with a forced zero in its first
position, the minimum lies below `(k-1)/(m(n-1))` times the sum of the
free costs. The sum may include the distinguished zero. -/
theorem minimum_le_forcedZero {k m n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hnm : n ≤ m)
    (w : Fin m → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hz : w ⟨0, by omega⟩ ⟨0, by omega⟩ = 0) :
    minimum k w ≤ (((k : ℝ) - 1) / ((m : ℝ) * ((n : ℝ) - 1))) *
      (∑ i, ∑ j, w i j) := by
  obtain ⟨T, rfl⟩ : ∃ T, k = T + 2 := ⟨k - 2, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  letI : NeZero M := ⟨by omega⟩
  letI : NeZero N := ⟨by omega⟩
  have e := minimum_le_succ (T := T) (M := M) (N := N) (by omega) (by omega) w hw hz
  have hkc : ((T + 2 : ℕ) : ℝ) - 1 = (T : ℝ) + 1 := by push_cast <;> ring
  have hnc : ((N + 1 : ℕ) : ℝ) - 1 = (N : ℝ) := by push_cast <;> ring
  have hmc : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by simp
  rw [hkc, hnc, hmc]
  exact e

end ForcedZeroMatching

import Mathlib

/-!
# A counterexample to the prime-modulus cyclic convolution inequality

Veronica Phan asked about a moment inequality for cyclic convolution in
MathOverflow question 512339. Jonathan Love asked whether the inequality
holds when the modulus is prime. The example below has degree two and
modulus seven. Its two input vectors are strictly positive and its output
vector is constant.

Source: https://mathoverflow.net/questions/512339
-/

namespace PrimeCyclic

open scoped BigOperators

noncomputable section

/-- The moment expression from the question, on a vector of length `m`. -/
def F {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  (∑ i, u i) * (∑ i, (u i) ^ 3) - (∑ i, (u i) ^ 2) ^ 2

/-- Convolution of a length-three filter with a vector indexed modulo seven. -/
def cyclicConvolution (x : Fin 3 → ℝ) (y : Fin 7 → ℝ) (k : Fin 7) : ℝ :=
  ∑ i : Fin 3, x i * y ⟨(k.val + 7 - i.val) % 7, Nat.mod_lt _ (by decide)⟩

private theorem sum3 (f : Fin 3 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_succ]
  ring

private theorem sum7 (f : Fin 7 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Fin.sum_univ_succ]
  ring

private theorem root_exists :
    ∃ t : ℝ, 1 < t ∧ t < 2 ∧ t ^ 3 - t ^ 2 - 2 * t + 1 = 0 := by
  let p : ℝ → ℝ := fun t => t ^ 3 - t ^ 2 - 2 * t + 1
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hsign : (0 : ℝ) ∈ Set.Ioo (p 1) (p 2) := by
    constructor <;> norm_num [p]
  obtain ⟨t, ht, hpt⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2)
    hp.continuousOn hsign
  exact ⟨t, ht.1, ht.2, hpt⟩

private def filterVector (t : ℝ) (i : Fin 3) : ℝ :=
  match i.val with
  | 1 => t
  | _ => 1

/-- These entries are four plus the antisymmetric sequence
    `(0, 1, -t, a, -a, t, -1)` with `a = t² - 1`. -/
private def inputVector (t : ℝ) (i : Fin 7) : ℝ :=
  match i.val with
  | 0 => 4
  | 1 => 5
  | 2 => 4 - t
  | 3 => 4 + (t ^ 2 - 1)
  | 4 => 4 - (t ^ 2 - 1)
  | 5 => 4 + t
  | _ => 3

private theorem convolution_constant (t : ℝ) (ht : t ^ 3 - t ^ 2 - 2 * t + 1 = 0) :
    cyclicConvolution (filterVector t) (inputVector t) = fun _ => 4 * (2 + t) := by
  funext k
  rw [cyclicConvolution, sum3]
  fin_cases k
  · change 1 * 4 + t * 3 + 1 * (4 + t) = 4 * (2 + t)
    ring
  · change 1 * 5 + t * 4 + 1 * 3 = 4 * (2 + t)
    ring
  · change 1 * (4 - t) + t * 5 + 1 * 4 = 4 * (2 + t)
    ring
  · change 1 * (4 + (t ^ 2 - 1)) + t * (4 - t) + 1 * 5 = 4 * (2 + t)
    ring
  · change 1 * (4 - (t ^ 2 - 1)) + t * (4 + (t ^ 2 - 1)) + 1 * (4 - t) = 4 * (2 + t)
    linear_combination ht
  · change 1 * (4 + t) + t * (4 - (t ^ 2 - 1)) + 1 * (4 + (t ^ 2 - 1)) = 4 * (2 + t)
    linear_combination -ht
  · change 1 * 3 + t * (4 + t) + 1 * (4 - (t ^ 2 - 1)) = 4 * (2 + t)
    ring

private theorem filter_moment (t : ℝ) : F (filterVector t) = 2 * t * (t - 1) ^ 2 := by
  simp only [F, sum3]
  change (1 + t + 1) * (1 ^ 3 + t ^ 3 + 1 ^ 3) -
    (1 ^ 2 + t ^ 2 + 1 ^ 2) ^ 2 = 2 * t * (t - 1) ^ 2
  ring

private theorem input_moment (t : ℝ) :
    F (inputVector t) =
      4 * (1 + t ^ 2 + (t ^ 2 - 1) ^ 2) * (56 - (1 + t ^ 2 + (t ^ 2 - 1) ^ 2)) := by
  simp only [F, sum7]
  let a : ℝ := t ^ 2 - 1
  change
    (4 + 5 + (4 - t) + (4 + a) + (4 - a) + (4 + t) + 3) *
      (4 ^ 3 + 5 ^ 3 + (4 - t) ^ 3 + (4 + a) ^ 3 + (4 - a) ^ 3 + (4 + t) ^ 3 + 3 ^ 3) -
      (4 ^ 2 + 5 ^ 2 + (4 - t) ^ 2 + (4 + a) ^ 2 + (4 - a) ^ 2 + (4 + t) ^ 2 + 3 ^ 2) ^ 2 =
    4 * (1 + t ^ 2 + a ^ 2) * (56 - (1 + t ^ 2 + a ^ 2))
  ring

/-- One pair of strictly positive vectors violates the cyclic inequality
    at prime modulus seven for every positive proposed constant. -/
theorem prime_cyclic_counterexample :
    Nat.Prime 7 ∧ 2 * 2 + 1 < 7 ∧
    ∃ (x : Fin 3 → ℝ) (y : Fin 7 → ℝ),
      (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
      0 < F x ∧ 0 < F y ∧ F (cyclicConvolution x y) = 0 ∧
      ∀ C : ℝ, 0 < C → ¬ C * F x * F y ≤ F (cyclicConvolution x y) := by
  obtain ⟨t, ht1, ht2, ht⟩ := root_exists
  have ht0 : 0 < t := by linarith
  have hlow : 0 < t ^ 2 - 1 := by
    nlinarith [mul_pos (sub_pos.mpr ht1) (show 0 < t + 1 by linarith)]
  have hupp : t ^ 2 - 1 < 3 := by
    nlinarith [mul_pos (sub_pos.mpr ht2) (show 0 < 2 + t by linarith)]
  have hx : 0 < F (filterVector t) := by
    rw [filter_moment]
    exact mul_pos (mul_pos (by norm_num) ht0) (pow_pos (sub_pos.mpr ht1) 2)
  have hy : 0 < F (inputVector t) := by
    rw [input_moment]
    have hS : 0 < 1 + t ^ 2 + (t ^ 2 - 1) ^ 2 := by positivity
    have hsmall : 1 + t ^ 2 + (t ^ 2 - 1) ^ 2 < 14 := by
      nlinarith [mul_pos (sub_pos.mpr hupp) (show 0 < 3 + (t ^ 2 - 1) by linarith)]
    exact mul_pos (mul_pos (by norm_num) hS) (by linarith)
  have hz : F (cyclicConvolution (filterVector t) (inputVector t)) = 0 := by
    rw [convolution_constant t ht]
    simp only [F, sum7]
    ring
  refine ⟨by decide, by decide, filterVector t, inputVector t, ?_, ?_, hx, hy, hz, ?_⟩
  · intro i
    fin_cases i <;> first | exact ht0 | exact (by norm_num : (0 : ℝ) < 1)
  · intro i
    fin_cases i
    · exact (by norm_num : (0 : ℝ) < 4)
    · exact (by norm_num : (0 : ℝ) < 5)
    · change 0 < 4 - t
      linarith
    · change 0 < 4 + (t ^ 2 - 1)
      linarith
    · change 0 < 4 - (t ^ 2 - 1)
      linarith
    · change 0 < 4 + t
      linarith
    · exact (by norm_num : (0 : ℝ) < 3)
  · intro C hC
    rw [hz]
    exact not_le_of_gt (mul_pos (mul_pos hC hx) hy)

end

end PrimeCyclic

#print axioms PrimeCyclic.prime_cyclic_counterexample

/-!
Research candidate for Jonathan Love's prime-modulus follow-up on MathOverflow 512339.
See the accompanying verification record for the checked artifact and its scope.
The import names the unchanged archived proof module from the standalone verification run.
-/

open scoped BigOperators

namespace PrimeCyclicCandidate

noncomputable section

def moment {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  (∑ j, u j) * (∑ j, (u j) ^ 3) - (∑ j, (u j) ^ 2) ^ 2

/-- Because `i ≤ n` and `2*n+1 < N`, adding one period before subtracting
represents `k-i` modulo `N` even when `k < i`. -/
def cyclic {n N : ℕ} (hSize : 2 * n + 1 < N)
    (x : Fin (n + 1) → ℝ) (y : Fin N → ℝ) (k : Fin N) : ℝ :=
  ∑ i : Fin (n + 1),
    x i * y ⟨(k.val + N - i.val) % N, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) hSize)⟩

/-- For each degree there is a positive constant for every admissible prime modulus
and all pairs of nonnegative real coefficient vectors. -/
def lowerBound : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, Nat.Prime N → ∀ hSize : 2 * n + 1 < N,
      ∀ (x : Fin (n + 1) → ℝ) (y : Fin N → ℝ),
        (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) →
          C * moment x * moment y ≤ moment (cyclic (n := n) hSize x y)

example {m : ℕ} (u : Fin m → ℝ) :
    moment u = _root_.PrimeCyclic.F u := rfl

example (hSize : 2 * (2 : ℕ) + 1 < 7) (x : Fin 3 → ℝ) (y : Fin 7 → ℝ) :
    cyclic (n := 2) (N := 7) hSize x y = _root_.PrimeCyclic.cyclicConvolution x y := rfl

theorem noLowerBound : ¬ lowerBound := by
  intro h
  obtain ⟨C, hC, bound⟩ := h 2
  obtain ⟨hPrime, hSize, x, y, hx, hy, _, _, _, fails⟩ :=
    _root_.PrimeCyclic.prime_cyclic_counterexample
  exact (fails C hC) (bound 7 hPrime hSize x y
    (fun i => le_of_lt (hx i)) (fun j => le_of_lt (hy j)))

end

end PrimeCyclicCandidate

/-!
Statement guard for the research candidate. See the verification record for its status.
-/

open scoped BigOperators

namespace PrimeCyclicCandidateGuard

noncomputable section

private def functional {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  (∑ i, u i) * (∑ i, (u i) ^ 3) - (∑ i, (u i) ^ 2) ^ 2

/-- This type spells out the conjecture under the negation, including the constant's
position, both coefficient domains, the modulus restriction, and the cyclic sum. -/
theorem exactStatement :
    ¬ (∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, Nat.Prime N → 2 * n + 1 < N →
        ∀ (x : Fin (n + 1) → ℝ) (y : Fin N → ℝ),
          (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) →
            let z : Fin N → ℝ := fun k =>
              ∑ i : Fin (n + 1),
                x i * y ⟨(k.val + N - i.val) % N,
                  Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩
            C * functional x * functional y ≤ functional z) :=
  _root_.PrimeCyclicCandidate.noLowerBound

end

end PrimeCyclicCandidateGuard

/- Standalone verification commands for the research candidate and its guard. -/
#print axioms PrimeCyclicCandidate.noLowerBound
#print axioms PrimeCyclicCandidateGuard.exactStatement
#eval Lean.versionString

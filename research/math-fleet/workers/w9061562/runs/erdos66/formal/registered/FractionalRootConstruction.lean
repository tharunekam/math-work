import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

open scoped BigOperators

namespace Erdos66FractionalRoot

def mass (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, u i

def triangle (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, u i * mass u (n - i)

theorem mass_succ (u : ℕ → ℝ) (n : ℕ) :
    mass u (n + 1) = mass u n + u n :=
  Finset.sum_range_succ _ _

/-- A cumulative convolution recursion with forcing mass at most one
    has every partial mass at most one. -/
theorem mass_le_one (u forcing : ℕ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hf : ∀ n, forcing n ≤ 1)
    (hrec : ∀ n, 2 * mass u (n + 1) = forcing n + triangle u n) :
    ∀ n, mass u n ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => norm_num [mass]
    | succ n =>
      have ht : triangle u n ≤ mass u n := by
        unfold triangle
        change (∑ i ∈ Finset.range n, u i * mass u (n - i)) ≤
          ∑ i ∈ Finset.range n, u i
        apply Finset.sum_le_sum
        intro i hi
        have hprev : mass u (n - i) ≤ 1 := ih (n - i) (by omega)
        simpa using mul_le_mul_of_nonneg_left hprev (hu i)
      have hp : mass u n ≤ 1 := ih n (Nat.lt_succ_self n)
      have hr := hrec n
      have hb := hf n
      linarith

theorem mass_nonneg (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (n : ℕ) :
    0 ≤ mass u n :=
  Finset.sum_nonneg (fun i _ => hu i)


def convolution (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), a i * b (n - i)

theorem triangle_succ (u : ℕ → ℝ) (n : ℕ) :
    triangle u (n + 1) = triangle u n + convolution u u n := by
  have hs : (∑ i ∈ Finset.range n, u i * mass u (n + 1 - i)) =
      (∑ i ∈ Finset.range n, u i * mass u (n - i)) +
      ∑ i ∈ Finset.range n, u i * u (n - i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [show n + 1 - i = (n - i) + 1 by omega, mass_succ, mul_add]
  unfold triangle convolution
  rw [Finset.sum_range_succ (f := fun i => u i * mass u (n + 1 - i)),
      Finset.sum_range_succ (f := fun i => u i * u (n - i)), hs]
  have h1 : mass u 1 = u 0 := by simp [mass]
  rw [show n + 1 - n = 1 by omega, h1, Nat.sub_self]
  ring

noncomputable def atom (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  (d n - d (n + 1) +
    ∑ i : Fin n, atom d i.val * atom d (n - 1 - i.val)) / 2
termination_by n
decreasing_by all_goals have hi := i.isLt; omega

theorem atom_rule (d : ℕ → ℝ) (n : ℕ) :
    2 * atom d n = d n - d (n + 1) +
      ∑ i ∈ Finset.range n, atom d i * atom d (n - 1 - i) := by
  conv_lhs => rw [atom]
  rw [← Fin.sum_univ_eq_sum_range (fun i => atom d i * atom d (n - 1 - i)) n]
  ring

theorem atom_nonneg (d : ℕ → ℝ) (hd : Antitone d) (n : ℕ) :
    0 ≤ atom d n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hs : 0 ≤ ∑ i ∈ Finset.range n, atom d i * atom d (n - 1 - i) := by
      apply Finset.sum_nonneg
      intro i hi
      have hit := Finset.mem_range.mp hi
      exact mul_nonneg (ih i hit) (ih _ (by omega))
    have he := atom_rule d n
    have ha := hd (Nat.le_succ n)
    linarith

theorem atom_cumulative (d : ℕ → ℝ) (h0 : d 0 = 1) (n : ℕ) :
    2 * mass (atom d) (n + 1) = (1 - d (n + 1)) + triangle (atom d) n := by
  induction n with
  | zero =>
    have he := atom_rule d 0
    simpa [mass, triangle, h0] using he
  | succ n ih =>
    have he : 2 * atom d (n + 1) = d (n + 1) - d (n + 2) +
        convolution (atom d) (atom d) n := by
      simpa [convolution] using atom_rule d (n + 1)
    rw [mass_succ (atom d) (n + 1), triangle_succ]
    linarith

def weight (u : ℕ → ℝ) (n : ℕ) : ℝ := 1 - mass u n

theorem weight_succ (u : ℕ → ℝ) (n : ℕ) :
    weight u (n + 1) = weight u n - u n := by
  simp only [weight, mass_succ]
  ring

theorem weight_antitone (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) :
    Antitone (weight u) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [weight_succ]
  linarith [hu n]


theorem convolution_comm (a b : ℕ → ℝ) (n : ℕ) :
    convolution a b n = convolution b a n := by
  unfold convolution
  calc
    _ = ∑ i ∈ Finset.range (n + 1), b (n - i) * a (n - (n - i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have ht := Finset.mem_range.mp hi
      rw [show n - (n - i) = i by omega, mul_comm]
    _ = _ := by
      simpa using Finset.sum_range_reflect (fun i => b i * a (n - i)) (n + 1)

theorem convolution_weight_succ (u : ℕ → ℝ) (n : ℕ) :
    convolution (weight u) (weight u) (n + 1) =
      convolution (weight u) (weight u) n + weight u (n + 1) -
        convolution (weight u) u n := by
  have hs : (∑ i ∈ Finset.range (n + 1), weight u i * weight u (n + 1 - i)) =
      convolution (weight u) (weight u) n - convolution (weight u) u n := by
    unfold convolution
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have ht := Finset.mem_range.mp hi
    rw [show n + 1 - i = (n - i) + 1 by omega, weight_succ, mul_sub]
  change (∑ i ∈ Finset.range ((n + 1) + 1), weight u i * weight u (n + 1 - i)) = _
  rw [Finset.sum_range_succ, hs, Nat.sub_self]
  have h0 : weight u 0 = 1 := by simp [weight, mass]
  rw [h0, mul_one]
  ring

theorem convolution_atom_weight (u : ℕ → ℝ) (n : ℕ) :
    convolution u (weight u) n = mass u (n + 1) - triangle u n := by
  have ht : (∑ i ∈ Finset.range (n + 1), u i * mass u (n - i)) = triangle u n := by
    rw [Finset.sum_range_succ]
    simp [triangle, mass]
  unfold convolution
  simp only [weight, mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [ht]
  rfl

def increment (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => g 0
  | n + 1 => g (n + 1) - g n

/-- A normalized concave sequence with nonnegative increments is the exact
    additive convolution square of an antitone sequence of probabilities. -/
theorem exists_fractional_square_root (g : ℕ → ℝ) (hg : g 0 = 1)
    (hn : ∀ n, 0 ≤ increment g n) (ha : Antitone (increment g)) :
    ∃ w : ℕ → ℝ, Antitone w ∧ (∀ n, 0 ≤ w n ∧ w n ≤ 1) ∧
      ∀ n, convolution w w n = g n := by
  let d := increment g
  let u := atom d
  have hd : d 0 = 1 := hg
  have hu : ∀ n, 0 ≤ u n := atom_nonneg d ha
  have hc : ∀ n, 2 * mass u (n + 1) = (1 - d (n + 1)) + triangle u n :=
    atom_cumulative d hd
  have hm : ∀ n, mass u n ≤ 1 :=
    mass_le_one u (fun n => 1 - d (n + 1)) hu (fun n => sub_le_self _ (hn _)) hc
  refine ⟨weight u, weight_antitone u hu, ?_, ?_⟩
  · intro n
    exact ⟨sub_nonneg.mpr (hm n), sub_le_self _ (mass_nonneg u hu n)⟩
  · intro n
    induction n with
    | zero => simp [convolution, weight, mass, hg]
    | succ n ih =>
      rw [convolution_weight_succ, convolution_comm (weight u) u n,
        convolution_atom_weight, ih]
      have hd' : d (n + 1) = g (n + 1) - g n := rfl
      change g n + (1 - mass u (n + 1)) - (mass u (n + 1) - triangle u n) = g (n + 1)
      linarith [hc n, hd']

end Erdos66FractionalRoot

#print axioms Erdos66FractionalRoot.exists_fractional_square_root

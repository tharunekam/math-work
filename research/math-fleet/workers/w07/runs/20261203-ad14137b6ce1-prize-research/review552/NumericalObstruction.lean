import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
An independent audit of the numerical approaches to Erdős 552(ii).
This file does not assert that the model below is a graph Ramsey number.
It proves that selected numerical inputs alone do not force an unbounded
negative square-root deficit. No original Erdős problem is solved here.
-/

namespace Erdos552NumericalAudit

/-- A deliberately abstract sequence, not a graph Ramsey function. -/
def model (n : ℕ) : ℕ := if n = 1 then 4 else n + n.sqrt + 1

@[simp] theorem model_zero : model 0 = 1 := by norm_num [model]
@[simp] theorem model_one : model 1 = 4 := by norm_num [model]
@[simp] theorem model_two : model 2 = 4 := by norm_num [model]

theorem model_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    model n = n + n.sqrt + 1 := by
  simp [model, show n ≠ 1 by omega]

theorem model_le_succ (n : ℕ) : model n ≤ model (n + 1) := by
  by_cases h0 : n = 0
  · subst n; norm_num
  by_cases h1 : n = 1
  · subst n; norm_num
  have hnext : n + 1 ≠ 1 := by omega
  have hsq : n.sqrt ≤ (n + 1).sqrt := Nat.sqrt_le_sqrt (Nat.le_succ n)
  simp only [model, if_neg h1, if_neg hnext]
  omega

theorem model_monotone : Monotone model :=
  monotone_nat_of_le_succ model_le_succ

/-- Chen's increment bound is compatible with this abstract model. -/
theorem chen_increment {n : ℕ} (hn : 1 ≤ n) :
    model (n + 1) ≤ model n + 2 := by
  by_cases h1 : n = 1
  · subst n; norm_num
  have hnext : n + 1 ≠ 1 := by omega
  have hsq : (n + 1).sqrt ≤ n.sqrt + 1 := Nat.sqrt_succ_le_succ_sqrt n
  simp only [model, if_neg h1, if_neg hnext]
  omega

/-- The model has the known exact square endpoints, even without primality. -/
theorem square_anchor {q : ℕ} (hq : 2 ≤ q) :
    model (q ^ 2) = q ^ 2 + q + 1 := by
  have hq2 : q ^ 2 ≠ 1 := by nlinarith
  simp only [model, if_neg hq2, Nat.sqrt_eq']

/-- The model also has the known exact value immediately after a square. -/
theorem square_succ_anchor {q : ℕ} (hq : 2 ≤ q) :
    model (q ^ 2 + 1) = q ^ 2 + q + 2 := by
  have hq2 : q ^ 2 + 1 ≠ 1 := by nlinarith
  have hs : (q ^ 2 + 1).sqrt = q := Nat.sqrt_add_eq' q (by omega)
  simp only [model, if_neg hq2, hs]
  omega

/-- The infinite-family upper bound from Boza holds in the model. -/
theorem boza_square_plus_three {m : ℕ} (hm : 2 ≤ m) :
    model (m ^ 2 + 3) ≤ m ^ 2 + m + 4 := by
  have hn : 2 ≤ m ^ 2 + 3 := by omega
  have hs : (m ^ 2 + 3).sqrt = m := Nat.sqrt_add_eq' m (by omega)
  rw [model_of_two_le hn, hs]
  omega

/-- Boza's numerical dichotomy holds in the abstract model. -/
theorem boza_dichotomy (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a + b ≤ model a ∨ model (a + b) ≤ a + 2 * b := by
  by_cases hfirst : a + b ≤ model a
  · exact Or.inl hfirst
  right
  have ha1 : a + 1 ≤ model a := by
    by_cases h : a = 1
    · subst a; norm_num
    · simp only [model, if_neg h]; omega
  have hb2 : 2 ≤ b := by omega
  have hbase : a + a.sqrt + 1 ≤ model a := by
    by_cases h : a = 1
    · subst a; norm_num
    · simp [model, h]
  have hs : a.sqrt + 2 ≤ b := by omega
  have hbound : a < (a.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' a
  have hsq : a + b < b ^ 2 := by
    have hsub : b - 1 + 1 = b := by omega
    have hcomp : a.sqrt + 1 ≤ b - 1 := by omega
    have hcompSq := Nat.mul_self_le_mul_self hcomp
    nlinarith
  have hsqrt : (a + b).sqrt < b := Nat.sqrt_lt'.mpr hsq
  have hab : 2 ≤ a + b := by omega
  rw [model_of_two_le hab]
  omega

/-- Every model value lies strictly above n + the real square root of n. -/
theorem model_above_sqrt (n : ℕ) :
    (n : ℝ) + Real.sqrt (n : ℝ) < (model n : ℝ) := by
  by_cases h1 : n = 1
  · subst n; norm_num
  have hs := Real.real_sqrt_lt_nat_sqrt_succ (a := n)
  simp only [model, if_neg h1, Nat.cast_add, Nat.cast_one]
  linarith

/-- In particular the target's negative-deficit inequality never holds for the model. -/
theorem no_positive_deficit (c : ℝ) (hc : 0 < c) (n : ℕ) :
    ¬ (model n : ℝ) ≤ (n : ℝ) + Real.sqrt n - c := by
  have h := model_above_sqrt n
  linarith

theorem deficit_set_empty (c : ℝ) (hc : 0 < c) :
    {n : ℕ | (model n : ℝ) ≤ (n : ℝ) + Real.sqrt n - c} = ∅ := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact no_positive_deficit c hc n


/-- Parsons' general upper bound is also compatible with the model. -/
theorem parsons_upper {n : ℕ} (hn : 2 ≤ n) :
    model n ≤ n + Nat.ceil (Real.sqrt (n : ℝ)) + 1 := by
  have hs : n.sqrt ≤ Nat.ceil (Real.sqrt (n : ℝ)) := by
    exact_mod_cast (Real.nat_sqrt_le_real_sqrt (a := n)).trans
      (Nat.le_ceil (Real.sqrt (n : ℝ)))
  rw [model_of_two_le hn]
  omega

/-- Only the enumerated numerical inputs are represented here.
No graph realization or complete table of known values is assumed. -/
structure NumericalInputs (f : ℕ → ℕ) : Prop where
  zero_value : f 0 = 1
  one_value : f 1 = 4
  monotone : Monotone f
  chen : ∀ n, 1 ≤ n → f (n + 1) ≤ f n + 2
  squares : ∀ q, Nat.Prime q → f (q ^ 2) = q ^ 2 + q + 1
  square_successors : ∀ q, Nat.Prime q → f (q ^ 2 + 1) = q ^ 2 + q + 2
  parsons : ∀ n, 2 ≤ n → f n ≤ n + Nat.ceil (Real.sqrt (n : ℝ)) + 1
  boza_family : ∀ m, 8 ≤ m → m % 6 = 2 → f (m ^ 2 + 3) ≤ m ^ 2 + m + 4
  boza_split : ∀ a b, 0 < a → 0 < b → a + b ≤ f a ∨ f (a + b) ≤ a + 2 * b

/-- All selected numerical inputs hold simultaneously. -/
theorem model_inputs : NumericalInputs model where
  zero_value := model_zero
  one_value := model_one
  monotone := model_monotone
  chen := fun _ hn => chen_increment hn
  squares := fun _ hq => square_anchor hq.two_le
  square_successors := fun _ hq => square_succ_anchor hq.two_le
  parsons := fun _ hn => parsons_upper hn
  boza_family := fun _ hm _ => boza_square_plus_three (by omega)
  boza_split := boza_dichotomy

/-- The formal shape of the prize question, abstracted to an arbitrary sequence. -/
def UnboundedDeficit (f : ℕ → ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → Set.Infinite {n : ℕ | (f n : ℝ) ≤ n + Real.sqrt n - c}

theorem model_not_unbounded_deficit : ¬ UnboundedDeficit model := by
  intro h
  have hbad := h 1 (by norm_num)
  rw [deficit_set_empty 1 (by norm_num)] at hbad
  simp at hbad

/-- The numerical assumptions alone cannot entail the positive prize conclusion.
This says nothing about whether the true graph Ramsey sequence satisfies it. -/
theorem selected_numerics_insufficient :
    ¬ (∀ f : ℕ → ℕ, NumericalInputs f → UnboundedDeficit f) := by
  intro h
  exact model_not_unbounded_deficit (h model model_inputs)

end Erdos552NumericalAudit

#print axioms Erdos552NumericalAudit.model_monotone
#print axioms Erdos552NumericalAudit.chen_increment
#print axioms Erdos552NumericalAudit.square_anchor
#print axioms Erdos552NumericalAudit.square_succ_anchor
#print axioms Erdos552NumericalAudit.boza_square_plus_three
#print axioms Erdos552NumericalAudit.boza_dichotomy
#print axioms Erdos552NumericalAudit.model_above_sqrt
#print axioms Erdos552NumericalAudit.deficit_set_empty

#print axioms Erdos552NumericalAudit.model_inputs
#print axioms Erdos552NumericalAudit.selected_numerics_insufficient

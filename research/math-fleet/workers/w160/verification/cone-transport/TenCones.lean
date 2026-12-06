import TenSigned

namespace W160TenCones
open W160TenPacket W160TenMeaning W160TenCover W160TenSigned W160Subdivision
open scoped BigOperators

abbrev Form := V → ℤ

def linear (xs : Array ℤ) : Form := fun i => xs[i.val]!

def evaluate (a : V → ℝ) (f : Form) : ℝ := ∑ i, a i * (f i : ℝ)

def rowAt : List Form → ℕ → Form
  | [], _ => fun _ => 0
  | r :: _, 0 => r
  | _ :: rs, n+1 => rowAt rs n

structure Dual where
  denominator : ℕ
  weights : List (ℕ × ℕ)
deriving Inhabited

def combine (path : List Form) : List (ℕ × ℕ) → Form
  | [] => fun _ => 0
  | p :: ps => fun i => (p.2 : ℤ) * rowAt path p.1 i + combine path ps i

def testDual (path : List Form) (f : Form) (d : Dual) : Bool :=
  decide (0 < d.denominator ∧ ∀ i : V, combine path d.weights i ≤ (d.denominator : ℤ) * f i)

private theorem combine_nonnegative (a : V → ℝ) (path : List Form)
    (valid : ∀ j, 0 ≤ evaluate a (rowAt path j)) (weights : List (ℕ × ℕ)) :
    0 ≤ evaluate a (combine path weights) := by
  induction weights with
  | nil => simp [evaluate, combine]
  | cons p ps ih =>
    have hs : evaluate a (combine path (p :: ps)) =
        (p.2 : ℝ) * evaluate a (rowAt path p.1) + evaluate a (combine path ps) := by
      unfold evaluate
      simp only [combine, Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs]
    exact add_nonneg (mul_nonneg (by exact_mod_cast Nat.zero_le p.2) (valid p.1)) ih

theorem dual_nonnegative (a : V → ℝ) (ha : ∀ i, 0 ≤ a i)
    (path : List Form) (valid : ∀ j, 0 ≤ evaluate a (rowAt path j))
    (f : Form) (d : Dual) (checked : testDual path f d = true) : 0 ≤ evaluate a f := by
  have h : 0 < d.denominator ∧ ∀ i : V, combine path d.weights i ≤ (d.denominator : ℤ) * f i :=
    of_decide_eq_true checked
  have hd : (0 : ℝ) < d.denominator := by exact_mod_cast h.1
  have lower : 0 ≤ (d.denominator : ℝ) * evaluate a f := by
    calc
      0 ≤ evaluate a (combine path d.weights) := combine_nonnegative a path valid d.weights
      _ ≤ ∑ i, a i * ((d.denominator : ℝ) * (f i : ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (ha i)
        exact_mod_cast h.2 i
      _ = (d.denominator : ℝ) * evaluate a f := by
        rw [evaluate, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
  by_contra failure
  exact (not_lt_of_ge lower) (mul_neg_of_pos_of_neg hd (lt_of_not_ge failure))

structure Chart where
  source : Array ℕ
  permutation : V ≃ V
  denominator : ℕ
  coefficients : V → V → ℤ

structure Honest (root : Array ℕ) (chart : Chart) : Prop where
  positive : 0 < chart.denominator
  preserves : ∀ x y, rel (chart.permutation x) (chart.permutation y) ↔ rel x y
  rows : ∀ i, (∑ k, chart.coefficients i k) = (chart.denominator : ℤ) ∧ ∀ x : V,
    (∑ k : V, chart.coefficients i k * (digit chart.source[k.val]! x.val : ℤ)) =
      (chart.denominator : ℤ) * (digit root[i.val]! (chart.permutation x).val : ℤ)
  sparse : Good chart.source

inductive Cover (n : ℕ) where
  | leaf (donor : Fin n) (proofs : V → Dual)
  | split (row : Form) (yes no : Cover n)

def validate {n : ℕ} (charts : Fin n → Chart) (path : List Form) : Cover n → Bool
  | .leaf donor proofs => decide (∀ k : V,
      testDual path (fun i => (charts donor).coefficients i k) (proofs k) = true)
  | .split row yes no =>
      validate charts (row :: path) yes && validate charts ((fun i => -row i) :: path) no

private theorem extend (a : V → ℝ) (path : List Form)
    (h : ∀ j, 0 ≤ evaluate a (rowAt path j)) (r : Form) (positive : 0 ≤ evaluate a r) :
    ∀ j, 0 ≤ evaluate a (rowAt (r :: path) j)
  | 0 => positive
  | n+1 => h n

private theorem descend {n : ℕ} (root : Array ℕ) (charts : Fin n → Chart)
    (honest : ∀ d, Honest root (charts d)) (a w : V → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h1 : (∑ i, a i) = 1) (hw : ∀ x, (∑ i, a i * mass root i x) = w x)
    (t : Cover n) (path : List Form) (valid : ∀ j, 0 ≤ evaluate a (rowAt path j))
    (checked : validate charts path t = true) :
    ∃ z : V → ℝ, (∀ x, 0 ≤ z x ∧ z x ≤ w x) ∧ (∑ x, z x) = 1/2 ∧
      W160Interpolation.edge rel z z ≤ 1/25 := by
  induction t generalizing path with
  | leaf donor proofs =>
    have accepted : ∀ k : V, testDual path (fun i => (charts donor).coefficients i k) (proofs k) = true :=
      of_decide_eq_true checked
    let h := honest donor
    apply transfer_at (charts donor).source (charts donor).permutation h.preserves h.sparse w
    apply signed_cover (charts donor).source root (charts donor).permutation (charts donor).denominator
      h.positive (charts donor).coefficients h.rows a w h1 hw
    exact fun k => dual_nonnegative a ha path valid _ (proofs k) (accepted k)
  | split row yes no ihYes ihNo =>
    have both : validate charts (row :: path) yes = true ∧
        validate charts ((fun i => -row i) :: path) no = true := Bool.and_eq_true_iff.mp checked
    by_cases sign : 0 ≤ evaluate a row
    · exact ihYes _ (extend a path valid row sign) both.1
    · have neg : 0 ≤ evaluate a (fun i => -row i) := by
        have eqn : evaluate a (fun i => -row i) = -evaluate a row := by
          simp [evaluate, Finset.sum_neg_distrib]
        rw [eqn]
        exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge sign))
      exact ihNo _ (extend a path valid _ neg) both.2

theorem transport {n : ℕ} (root : Array ℕ) (charts : Fin n → Chart)
    (honest : ∀ d, Honest root (charts d)) (t : Cover n)
    (checked : validate charts [] t = true) : Good root := by
  intro w hw
  obtain ⟨a,ha,h1,hw⟩ := hw
  exact descend root charts honest a w ha h1 hw t []
    (fun j => by simp [rowAt, evaluate]) checked

end W160TenCones

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Ramsey165.Structural

/-- In a simple triangle-free graph, edge maximality says that
every pair of distinct nonadjacent vertices has a common neighbor. -/
def Saturated {V : Type*} (A : V → V → Prop) : Prop :=
  ∀ ⦃x y⦄, x ≠ y → ¬ A x y → ∃ z, A x z ∧ A y z

/-- A triangle-free relation written using only adjacency. -/
def TriangleFree {V : Type*} (A : V → V → Prop) : Prop :=
  ∀ ⦃x y z⦄, A x y → A y z → A z x → False

/-- Each fibre of a homomorphism from a saturated simple graph into a
triangle-free loopless graph consists of vertices with equal open neighborhoods. -/
theorem fibre_twins {V W : Type*} {A : V → V → Prop} {B : W → W → Prop}
    (symmA : ∀ ⦃u v⦄, A u v → A v u) (sat : Saturated A)
    (irrB : ∀ w, ¬ B w w) (triB : TriangleFree B)
    {f : V → W} (hom : ∀ ⦃u v⦄, A u v → B (f u) (f v))
    {u v : V} (same : f u = f v) (x : V) : A u x ↔ A v x := by
  have side : ∀ {u v : V}, f u = f v → A u x → A v x := by
    intro a b eqn hax
    by_contra hn
    have hxb : x ≠ b := by
      intro e
      subst x
      have h := hom hax
      rw [eqn] at h
      exact irrB (f b) h
    have hnb : ¬ A x b := fun h => hn (symmA h)
    obtain ⟨y,hxy,hby⟩ := sat hxb hnb
    exact triB (hom hax) (hom hxy) (eqn.symm ▸ hom (symmA hby))
  exact ⟨side same, side same.symm⟩

/-- Shearer's degree-sensitive lower-bound function from his 1991 paper. -/
def shearer : ℕ → ℚ
  | 0 => 1
  | d+1 => (1 + ((d:ℚ)+1)*d*shearer d) / (((d:ℚ)+1)^2 + 1)

theorem shearer_positive_degree_bound : ∀ k : ℕ, shearer (k+1) ≤ 1/2 := by
  intro k
  induction k with
  | zero => decide +kernel
  | succ n ih =>
    rw [shearer, div_le_iff₀ (by positivity)]
    push_cast
    have h : (0:ℚ) ≤ (n+1+1:ℚ)*(n+1) := by positivity
    have m := mul_le_mul_of_nonneg_left ih h
    nlinarith

/-- Monotone rescaled scores bound the contribution of each sampled
closed neighborhood, including the cases with zero or one retained vertex. -/
def scaled : ℕ → ℚ
  | 0 => 0
  | d+1 => ((d:ℚ)+1)*shearer d

theorem scaled_mono : Monotone scaled := by
  apply monotone_nat_of_le_succ
  intro d
  cases d with
  | zero => decide +kernel
  | succ t =>
    cases t with
    | zero => decide +kernel
    | succ k =>
      simp only [scaled]
      rw [show shearer (k+1+1) = _ from shearer.eq_2 _, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      push_cast
      have ih := shearer_positive_degree_bound k
      have m := mul_le_mul_of_nonneg_left ih (show (0:ℚ) ≤ 2*((k:ℚ)+2) by positivity)
      nlinarith

/-- Averaging rescaled closed-neighborhood scores against any finite law
of the retained cardinality gives at most the full score times the degree plus one. -/
theorem expected_scaled_le {ι : Type*} (S : Finset ι) (mass : ι → ℚ)
    (j : ι → ℕ) (d : ℕ) (nonneg : ∀ i ∈ S, 0 ≤ mass i)
    (normalized : ∑ i ∈ S, mass i = 1) (bound : ∀ i ∈ S, j i ≤ d+1) :
    ∑ i ∈ S, mass i * scaled (j i) ≤ scaled (d+1) := by
  calc
    _ ≤ ∑ i ∈ S, mass i * scaled (d+1) :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
        (scaled_mono (bound i hi)) (nonneg i hi))
    _ = _ := by rw [← Finset.sum_mul, normalized, one_mul]

end Ramsey165.Structural

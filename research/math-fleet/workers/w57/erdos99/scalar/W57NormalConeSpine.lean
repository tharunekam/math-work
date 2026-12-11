import Mathlib

namespace W57.NormalConeSpine

/-- Strict projection arcs: neutral contacts and neutral diameters are both omitted. -/
def Arc {ι : Type*} (U T : ι → ι → Prop) (p : ι → ℝ) (i j : ι) : Prop :=
  (U i j ∧ p j < p i) ∨ (T i j ∧ p i < p j)

/-- A failure of reachability supplies a cut satisfying the weak first-order
contact and diameter translation inequalities, including neutral diameters. -/
theorem weak_cut_of_not_reaches {ι : Type*} (U T : ι → ι → Prop)
    (p : ι → ℝ) (a b : ι) (hab : ¬ Relation.ReflTransGen (Arc U T p) a b) :
    ∃ S : Set ι, a ∈ S ∧ b ∉ S ∧
      (∀ i ∈ S, ∀ j ∉ S, U i j → p i ≤ p j) ∧
      (∀ i ∈ S, ∀ j ∉ S, T i j → p j ≤ p i) := by
  let S : Set ι := {i | Relation.ReflTransGen (Arc U T p) a i}
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · exact Relation.ReflTransGen.refl
  · exact hab
  · intro i hi j hj hu
    change Relation.ReflTransGen (Arc U T p) a i at hi
    change ¬ Relation.ReflTransGen (Arc U T p) a j at hj
    apply le_of_not_gt
    intro h
    exact hj (hi.tail (Or.inl ⟨hu,h⟩))
  · intro i hi j hj ht
    change Relation.ReflTransGen (Arc U T p) a i at hi
    change ¬ Relation.ReflTransGen (Arc U T p) a j at hj
    apply le_of_not_gt
    intro h
    exact hj (hi.tail (Or.inr ⟨ht,h⟩))

/-- If every nontrivial weak translation cut is excluded, the neutral-free
projection relation is strongly connected. -/
theorem strong_of_no_weak_cut {ι : Type*} (U T : ι → ι → Prop) (p : ι → ℝ)
    (h : ∀ S : Set ι, (∃ i, i ∈ S) → (∃ j, j ∉ S) →
      ¬ ((∀ i ∈ S, ∀ j ∉ S, U i j → p i ≤ p j) ∧
         (∀ i ∈ S, ∀ j ∉ S, T i j → p j ≤ p i))) :
    ∀ a b, Relation.ReflTransGen (Arc U T p) a b := by
  intro a b
  by_contra hab
  obtain ⟨S,ha,hb,hU,hT⟩ := weak_cut_of_not_reaches U T p a b hab
  exact h S ⟨a,ha⟩ ⟨b,hb⟩ ⟨hU,hT⟩

/-- The two crossed diameter constraints preclude two distinct starts
with the same oriented diameter displacement. -/
theorem parallel_pair_same_start (D x y : ℝ)
    (h₁ : (D+x)^2+y^2 ≤ D^2) (h₂ : (D-x)^2+y^2 ≤ D^2) :
    x = 0 ∧ y = 0 := by
  have h : x^2+y^2 ≤ 0 := by nlinarith
  constructor
  · by_contra hn
    have hp := sq_pos_of_ne_zero hn
    nlinarith [sq_nonneg y]
  · by_contra hn
    have hp := sq_pos_of_ne_zero hn
    nlinarith [sq_nonneg x]

/-- The acceleration along the sole neutral diameter is harmless for
every neutral unit contact, not only one parallel to that diameter. -/
theorem neutral_contact_gain (a c t : ℝ) (ha : a ≤ 1) (hc : 0 ≤ c)
    (hc' : 2*c < 1) (ht : 0 < t) :
    0 < (1-2*c*a)*t^2+c^2*t^4 := by
  have hh : 0 ≤ c*(1-a) := mul_nonneg hc (by linarith)
  have hpos : 0 < 1-2*c*a := by nlinarith
  have hp : 0 < (1-2*c*a)*t^2 := mul_pos hpos (by positivity)
  have hq : 0 ≤ c^2*t^4 := by positivity
  linarith

theorem neutral_diameter_gain (D c t : ℝ) (ht : 0 < t)
    (hsmall : c^2*t^2 < 2*D*c-1) :
    (1-2*D*c)*t^2+c^2*t^4 < 0 := by
  have h : 0 < (2*D*c-1-c^2*t^2)*t^2 :=
    mul_pos (by linarith) (by positivity)
  nlinarith

/-- An antitone-order violation cannot be explained by a shared cross
endpoint if vertices with both signs occur only at the extreme bands. -/
theorem mixed_shared_endpoint_interior (i j k l b : ℕ)
    (hi : i < k) (hj : j < l) (hk : k < b) (hl : l < b)
    (hm₁ : i = l → i = 0 ∨ i+1 = b)
    (hm₂ : k = j → k = 0 ∨ k+1 = b) :
    i ≠ l ∧ k ≠ j := by
  constructor
  · intro h
    rcases hm₁ h with h0 | h1 <;> omega
  · intro h
    rcases hm₂ h with h0 | h1 <;> omega

/-- The exact arc-length count interface: n consecutive gaps of size
at least 1/D require total angular length at least n/D. -/
theorem ordered_angle_budget (n : ℕ) (D δ : ℝ) (hD : 0 < D)
    (a : ℕ → ℝ) (hstep : ∀ i < n, 1 ≤ D * (a (i+1)-a i))
    (hspan : a n-a 0 ≤ δ) : (n : ℝ) ≤ D*δ := by
  have h : ∀ k ≤ n, (k : ℝ) ≤ D*(a k-a 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hprev := ih (by omega)
      have hs := hstep k hk'
      push_cast
      nlinarith
  exact le_trans (h n le_rfl) (mul_le_mul_of_nonneg_left hspan hD.le)

end W57.NormalConeSpine

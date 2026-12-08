prelude
import Init.Data.Nat.Lemmas
import Init.Omega

/-! A uniform cutoff estimate for the moving base-nine chains. The bound
depends only on the starting vertex, the chosen threshold and the depth.
It does not require choosing an infinite sequence of successors first. -/
namespace SunBaseNineEffective

def tower (d S : Nat) : Nat := match d with
  | 0 => S
  | n+1 => 3^(tower n S)

def prefixProduct (p : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => prefixProduct p n * p n

theorem tier_bound (p : Nat → Nat) (step : ∀ n, p (n+1) ≤ 3^(p n))
    {i S : Nat} (start : p i ≤ S) (d : Nat) : p (i+d) ≤ tower d S := by
  induction d with
  | zero => exact start
  | succ d ih => exact Nat.le_trans (step (i+d)) (Nat.pow_le_pow_right (by decide) ih)

private theorem prefix_pos {p : Nat → Nat} (pos : ∀ n, 0 < p n) (n : Nat) :
    0 < prefixProduct p n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih => exact Nat.mul_pos ih (pos n)

private theorem prefix_ge_power {p : Nat → Nat} (pos : ∀ n, 0 < p n)
    (mono : ∀ i j, i ≤ j → p i ≤ p j) {i S : Nat} (hs : S ≤ p i) (d : Nat) :
    S^d ≤ prefixProduct p (i+d) := by
  induction d with
  | zero => exact prefix_pos pos i
  | succ d ih =>
    exact Nat.mul_le_mul ih (Nat.le_trans hs (mono i (i+d) (Nat.le_add_right i d)))

/-- P is the last vertex of a prefix of product at most 2E. For every d
preceding vertices, either P is at most a tower of d threes above S, or
those vertices contribute enough to force S^d times P to be at most 2E. -/
theorem pre_crossing_alternative (p : Nat → Nat) (pos : ∀ n, 0 < p n)
    (mono : ∀ i j, i ≤ j → p i ≤ p j) (step : ∀ n, p (n+1) ≤ 3^(p n))
    (i d S E : Nat) (before : prefixProduct p (i+d+1) ≤ 2*E) :
    p (i+d) ≤ tower d S ∨ S^d*p (i+d) ≤ 2*E := by
  by_cases h : p i ≤ S
  · exact Or.inl (tier_bound p step h d)
  · exact Or.inr (Nat.le_trans
      (Nat.mul_le_mul_right (p (i+d)) (prefix_ge_power pos mono (Nat.le_of_lt (Nat.lt_of_not_ge h)) d))
      before)

/-- Different thresholds retain the separate iterated-log savings.
The k-th lower threshold applies to the k-th vertex beginning at i. -/
theorem threshold_product (p s : Nat → Nat) (i d : Nat) (pos : ∀ n, 0 < p n)
    (cover : ∀ k, k < d → s k ≤ p (i+k)) :
    prefixProduct s d ≤ prefixProduct p (i+d) := by
  induction d with
  | zero => exact prefix_pos pos i
  | succ d ih =>
    exact Nat.mul_le_mul (ih (fun k hk => cover k (Nat.lt_succ_of_lt hk))) (cover d (Nat.lt_succ_self d))

theorem pre_crossing_product (p s : Nat → Nat) (i d E : Nat) (pos : ∀ n, 0 < p n)
    (cover : ∀ k, k < d → s k ≤ p (i+k)) (before : prefixProduct p (i+d+1) ≤ 2*E) :
    prefixProduct s d * p (i+d) ≤ 2*E :=
  Nat.le_trans (Nat.mul_le_mul_right _ (threshold_product p s i d pos cover)) before

/-- All thresholds can be tested against the single terminal vertex P.
The required tests are integer inequalities and involve no real logarithms. -/
theorem terminal_threshold_product (p s : Nat → Nat) (i d E : Nat)
    (pos : ∀ n, 0 < p n) (step : ∀ n, p (n+1) ≤ 3^(p n))
    (large : ∀ k, k < d → tower (d-k) (s k-1) < p (i+d))
    (before : prefixProduct p (i+d+1) ≤ 2*E) :
    prefixProduct s d * p (i+d) ≤ 2*E := by
  apply pre_crossing_product p s i d E pos _ before
  intro k hk
  apply Nat.le_of_not_lt
  intro h
  have hs : p (i+k) ≤ s k-1 := by omega
  have bound := tier_bound p step hs (d-k)
  rw [show i+k+(d-k) = i+d by omega] at bound
  exact Nat.not_lt_of_ge bound (large k hk)

#print axioms terminal_threshold_product
#print axioms tier_bound
#print axioms pre_crossing_alternative
#print axioms threshold_product
#print axioms pre_crossing_product
end SunBaseNineEffective

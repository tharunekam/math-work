import UnitaryOrdinaryPaths

/-! Prime successor certificates specialized to a unitary perfect number whose
unique repeated odd prime is 53. -/
namespace Unitary53OddPaths

abbrev follows := UnitaryOrdinaryPaths.follows

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    {good : List ℕ} (ordinary : ∀ p ∈ good, p.Prime ∧ p ≠ 2 ∧ p ≠ 53)

include unique ordinary

private theorem simple_vertices :
    ∀ p ∈ good, p.Prime ∧ p ≠ 2 ∧ ¬ p^2 ∣ n := by
  intro p hp
  obtain ⟨prime, p2, p53⟩ := ordinary p hp
  exact ⟨prime, p2, fun square => p53 ((unique p).mp ⟨prime, p2, square⟩)⟩

include h

private theorem seed {m q : ℕ} (qm : q ∈ good) (root : q ∣ 53^m+1)
    (level : n.factorization 53 % (2*m) = m) : q ∣ n := by
  have n53 : 53 ∣ n := (by decide : 53 ∣ 53^2).trans ((unique 53).mpr rfl).2.2
  obtain ⟨qp, q2, _⟩ := ordinary q qm
  exact UnitaryOrdinaryPaths.seed h (by norm_num : Nat.Prime 53) n53 qp q2 level root

/-- One terminal component supplies a square of an ordinary odd prime. -/
theorem square_path {m q p r : ℕ} (xs : List ℕ) (qm : q ∈ good) (rm : r ∈ good)
    (route : follows good q p xs = true) (square : r^2 ∣ p+1) (modular : q ∣ 53^m+1) :
    n.factorization 53 % (2*m) ≠ m := by
  intro level
  exact UnitaryOrdinaryPaths.square h (simple_vertices unique ordinary) xs qm rm
    (seed h unique ordinary qm modular level) route square

/-- Two different terminal components supply the same ordinary odd prime. -/
theorem meeting_paths {m q p s r : ℕ} (xs ys : List ℕ) (qm : q ∈ good) (rm : r ∈ good)
    (left : follows good q p xs = true) (right : follows good q s ys = true)
    (distinct : p ≠ s) (dp : r ∣ p+1) (ds : r ∣ s+1) (modular : q ∣ 53^m+1) :
    n.factorization 53 % (2*m) ≠ m := by
  intro level
  exact UnitaryOrdinaryPaths.collision h (simple_vertices unique ordinary) xs ys qm rm
    (seed h unique ordinary qm modular level) left right distinct dp ds

end Unitary53OddPaths

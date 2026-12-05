import UnitaryOrdinaryPaths
import Unitary53Seed23

/-! Prime successor paths from the secondary unitary component.
The two exceptional odd primes are 53 and 970157363036161. -/
namespace UnitarySecondaryOddPaths

def second : ℕ := 970157363036161

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (present : second ∣ n)
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = second)
    {good : List ℕ} (ordinary : ∀ p ∈ good, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ≠ second)

include cover ordinary in
private theorem simple_vertices : ∀ p ∈ good, p.Prime ∧ p ≠ 2 ∧ ¬p^2 ∣ n := by
  intro p hp
  obtain ⟨prime, p2, p53, pq⟩ := ordinary p hp
  refine ⟨prime, p2, ?_⟩
  intro square
  exact (cover p prime p2 square).elim p53 pq

include h present ordinary in
private theorem seed {m q : ℕ} (qm : q ∈ good) (certificate : q ∣ second^m+1)
    (level : n.factorization second % (2*m) = m) : q ∣ n := by
  obtain ⟨prime, p2, _, _⟩ := ordinary q qm
  exact UnitaryOrdinaryPaths.seed h Unitary53Level23.seed_prime present prime p2 level certificate

include h present cover ordinary

/-- A square in one terminal successor forces a third repeated odd prime. -/
theorem square_path {m q p r : ℕ} (xs : List ℕ) (qm : q ∈ good) (rm : r ∈ good)
    (route : UnitaryOrdinaryPaths.follows good q p xs = true) (square : r^2 ∣ p+1)
    (modular : q ∣ second^m+1) : n.factorization second % (2*m) ≠ m := by
  intro level
  exact UnitaryOrdinaryPaths.square h (simple_vertices cover ordinary) xs qm rm
    (seed h present ordinary qm modular level) route square

/-- Two distinct successor components supply one ordinary odd prime twice. -/
theorem meeting_paths {m q p s r : ℕ} (xs ys : List ℕ) (qm : q ∈ good) (rm : r ∈ good)
    (left : UnitaryOrdinaryPaths.follows good q p xs = true)
    (right : UnitaryOrdinaryPaths.follows good q s ys = true)
    (distinct : p ≠ s) (dp : r ∣ p+1) (ds : r ∣ s+1) (modular : q ∣ second^m+1) :
    n.factorization second % (2*m) ≠ m := by
  intro level
  exact UnitaryOrdinaryPaths.collision h (simple_vertices cover ordinary) xs ys qm rm
    (seed h present ordinary qm modular level) left right distinct dp ds

end UnitarySecondaryOddPaths

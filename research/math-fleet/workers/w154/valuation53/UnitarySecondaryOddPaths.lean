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

omit h present cover ordinary

/-- A bounded residue certificate avoids constructing the full integer second^m at closed inputs. -/
abbrev residue (m q fuel : ℕ) : Prop :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % q)
    (fun _ ih k => (ih (k / 16)) ^ 16 * second ^ (k % 16) % q) fuel m = q - 1

private theorem residue_dvd {m q fuel : ℕ} (hm : m < 16 ^ fuel) (hq : 1 ≤ q)
    (cert : residue m q fuel) : q ∣ second ^ m + 1 :=
  Repeated53Levels.dvd_pow_add_one_of_powMod second m q fuel hm hq cert

include h present cover ordinary

/-- A path ending in a square, certified entirely by small modular computations. -/
theorem square_path_cert {m q p r fuel : ℕ} (xs : List ℕ) (qm : q ∈ good) (rm : r ∈ good)
    (route : UnitaryOrdinaryPaths.follows good q p xs = true) (square : r ^ 2 ∣ p + 1)
    (hm : m < 16 ^ fuel) (hq : 1 ≤ q) (cert : residue m q fuel) :
    n.factorization second % (2 * m) ≠ m :=
  square_path h present cover ordinary xs qm rm route square (residue_dvd hm hq cert)

/-- Two paths meeting at one ordinary prime, with a bounded modular certificate. -/
theorem meeting_paths_cert {m q p s r fuel : ℕ} (xs ys : List ℕ) (qm : q ∈ good) (rm : r ∈ good)
    (left : UnitaryOrdinaryPaths.follows good q p xs = true)
    (right : UnitaryOrdinaryPaths.follows good q s ys = true)
    (distinct : p ≠ s) (dp : r ∣ p+1) (ds : r ∣ s+1)
    (hm : m < 16 ^ fuel) (hq : 1 ≤ q) (cert : residue m q fuel) :
    n.factorization second % (2 * m) ≠ m :=
  meeting_paths h present cover ordinary xs ys qm rm left right distinct dp ds (residue_dvd hm hq cert)

end UnitarySecondaryOddPaths

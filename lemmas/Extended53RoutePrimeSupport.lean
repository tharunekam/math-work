prelude
import Level18RouteCriterion
import PrimeCertificateCounting

/-! Certification of ordinary prime vertices on the level-18 successor routes. -/
namespace Extended53RoutePrimeSupport

open Level18RouteCriterion
open PartitionPrimeCertificate (ByDivisors)

/-- The usual divisor characterization of a prime, excluding the even and repeated primes. -/
def Ordinary (p : Nat) : Prop := ByDivisors p ∧ p ≠ 2 ∧ p ≠ 53

def EligibleList (xs : List Nat) : Prop := ∀ p ∈ xs, Ordinary p

theorem noVertices : EligibleList [] := fun _ h => nomatch h

theorem consVertex {p : Nat} {xs : List Nat} (hp : ByDivisors p)
    (outside : decide (p ≠ 2 ∧ p ≠ 53) = true) (rest : EligibleList xs) :
    EligibleList (p :: xs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | mem
  · exact ⟨hp, of_decide_eq_true outside⟩
  · exact rest _ mem

def Covered (rs : List Row) : Prop := ∀ w ∈ rs, EligibleList (localVertices w)

theorem noRows : Covered [] := fun _ h => nomatch h

theorem consRow {w : Row} {rs : List Row} (here : EligibleList (localVertices w)) (rest : Covered rs) :
    Covered (w :: rs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | mem
  · exact here
  · exact rest _ mem

theorem appendRows {xs ys : List Row} (left : Covered xs) (right : Covered ys) :
    Covered (xs ++ ys) := by
  intro w h
  exact (List.mem_append.mp h).elim (left w) (right w)

end Extended53RoutePrimeSupport

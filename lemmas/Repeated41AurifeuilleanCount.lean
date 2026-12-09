module
prelude
public import Repeated41SectorSeeds
public import Repeated41SectorValues

public section
namespace Repeated41SectorValues
open Repeated41ForestSplit Repeated41SectorCount Repeated41FactorizationCover

/-- Starting from the complete ordinary-prime cover and actual coprime odd
indices of the half-exponent, construct both Aurifeuillean factors as explicit
integers, take their prime factors, propagate ownership and count unanchored
forests. Every hypothesis about individual seed lists is derived. -/
theorem rooted_aurifeuillean_counts (F : Factorization)
    (prime_gt_one : ∀ p, F.prime p → 1 < p)
    {P rootsB rootsR : List Nat} {children : Nat → List Nat}
    (nd : P.Nodup) (cover : P.Perm ((rootsB++rootsR)++P.flatMap children))
    (five : 5 ∈ rootsB) (known : ∀ p ∈ core10, p ∈ P)
    (coreChild : ∀ p ∈ core10, ∀ q ∈ core10, q ∣ p+1 → q ∈ children p)
    (decreases : ∀ p ∈ P, ∀ q ∈ children p, q < p)
    (rs : List Nat) (distinct : rs.Nodup) {u : Nat} (uOdd : u%2=1)
    (no25 : ¬25∣4^u+1) (binary : ∀ q ∈ F.factors (4^u+1), q ∈ rootsB)
    (indices : ∀ r ∈ rs, r%2=1 ∧ 5≤r ∧ r∣u)
    (coprime : ∀ r ∈ rs, ∀ s ∈ rs, r≠s → Nat.gcd r s=1) :
    ∃ source : Nat → Supplier,
      (∀ q ∈ rootsB, source q = .binary) ∧ (∀ q ∈ rootsR, source q = .repeated) ∧
      (∀ p ∈ P, ∀ q ∈ children p, source q = .ordinary p) ∧
      let seeds := fun i => F.factors (value i)
      let tag := owner P.sum source (rootLabel (allIds rs) seeds)
      (∀ i ∈ allIds rs, ∀ q ∈ seeds i, tag q = some i) ∧
      (∀ i ∈ allIds rs, ∃ q ∈ rootsB, tag q = some i) ∧
      ((allIds rs).filter (touches tag)).length ≤ 4 ∧
      2*rs.length-4 ≤ ((allIds rs).filter (fun i => !(touches tag i))).length ∧
      rs.length-4 ≤ ((noFiveIds rs).filter (fun i => !(touches tag i))).length := by
  obtain ⟨large,divides,fiveFree,separate⟩ := values rs uOdd no25 indices coprime
  exact Repeated41SectorSeeds.rooted_counts_of_factors F prime_gt_one nd cover five known
    coreChild decreases rs distinct (Nat.succ_ne_zero _) binary value large divides fiveFree separate

end Repeated41SectorValues
#print axioms Repeated41SectorValues.rooted_aurifeuillean_counts

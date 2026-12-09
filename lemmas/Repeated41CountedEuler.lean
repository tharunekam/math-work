module
prelude
public import Repeated41SectorEuler

public section
namespace Repeated41SectorEuler
open Repeated41ForestSplit Repeated41SectorCount Repeated41FactorizationCover Repeated41SectorValues

/-- Both unanchored counts and every Euler product identity hold for a single
supplier forest and the same explicitly constructed set of sector labels. -/
theorem counted_euler (F : Factorization)
    (prime_gt_one : ∀ p, F.prime p → 1 < p)
    {P rootsB rootsR : List Nat} {children : Nat → List Nat} {w v : Nat → Nat}
    (nd : P.Nodup) (cover : P.Perm ((rootsB++rootsR)++P.flatMap children))
    (five : 5 ∈ rootsB) (known : ∀ p ∈ core10, p ∈ P)
    (coreChild : ∀ p ∈ core10, ∀ q ∈ core10, q ∣ p+1 → q ∈ children p)
    (decreases : ∀ p ∈ P, ∀ q ∈ children p, q < p)
    (rows : ∀ p ∈ P, p+1=2^(w p)*41^(v p)*(children p).prod)
    (rs : List Nat) (distinct : rs.Nodup) {u : Nat} (uOdd : u%2=1)
    (no25 : ¬25∣4^u+1) (binary : rootsB = F.factors (4^u+1))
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
      rs.length-4 ≤ ((noFiveIds rs).filter (fun i => !(touches tag i))).length ∧
      ∀ i ∈ allIds rs,
        let S := P.filter (fun q => decide (tag q = some i))
        value i * num S = 2^(weight w S)*41^(weight v S)*S.prod := by
  subst rootsB
  obtain ⟨src,hb,hr,hp,mem,nonempty,cap,unc,nof⟩ :=
    rooted_aurifeuillean_counts F prime_gt_one nd cover five known coreChild decreases rs distinct
      uOdd no25 (fun _ h => h) indices coprime
  exact ⟨src,hb,hr,hp,mem,nonempty,cap,unc,nof,identity_for_source F prime_gt_one nd cover
    decreases rows rs uOdd no25 indices coprime src hb hr hp⟩

end Repeated41SectorEuler
#print axioms Repeated41SectorEuler.counted_euler

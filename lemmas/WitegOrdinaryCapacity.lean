import OrdinaryProduct
import WitegTerminalCoverage
import WitegStripSupport
import WitegAllocatedMass

/-! The six-slab abundance and terminal bounds now use the same definition of
a terminal, with the stripped cost from the ordinary unitary-product ledger. -/
namespace WitegOrdinaryCapacity

open WitegRefinedPrices WitegTagCancellation WitegSixSlabFloor
open scoped Classical

theorem stripped_iff_terminal {w z p : ℕ} (hw : w.Prime) (hz : z.Prime) :
    OrdinaryProduct.strip w z (p+1) = 1 ↔ WitegTerminalCoverage.terminal w z p := by
  change WitegStripSupport.residual w z (p+1) = 1 ↔ (p+1).primeFactors ⊆ {2,w,z}
  exact WitegStripSupport.residual_one_iff (Nat.succ_ne_zero p) hw hz

theorem ordinary_abundance {tags pending : List ℕ} {L Z w z : ℕ} {permit : ℕ → Bool}
    (hL : 2 ≤ L) (evenL : L % 2 = 0)
    (hw : w.Prime) (hz : z.Prime) (hw2 : w ≠ 2) (hz2 : z ≠ 2) (hzw : z ≠ w)
    (zFloor : min L Z ≤ z)
    (poolDistinct : (tags ++ pending).Nodup)
    (prime : ∀ q ∈ tags ++ pending, q.Prime)
    (ledger : (pending.map (fun p => OrdinaryProduct.strip w z (p+1))).prod ∣ tags.prod * pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ permit p = true ∧ 2 ∣ p+1) :
    product (fun p => ratio (max 2 p)) pending ≤
      product (cost tags fun q => max (max L (2*q-1)) (tagFloor L Z w tags permit q)) tags *
      product (fun p => if WitegTerminalCoverage.terminal w z p then cap (max 2 p) else 1) pending := by
  have ready (p : ℕ) (hp : p ∈ pending) :
      L ≤ p ∧ permit p = true ∧ ∃ k i j : ℕ, 0 < k ∧
        (w^i * (z^j * OrdinaryProduct.strip w z (p+1))) % 2 = 1 ∧
        p+1 = 2^k * (w^i * (z^j * OrdinaryProduct.strip w z (p+1))) ∧
        (0 < j → min L Z ≤ z) := by
    obtain ⟨lo,permitted,even⟩ := ground p hp
    obtain ⟨positive,odd,form⟩ := WitegStripSupport.split_successor hw2 hz2 hzw even
    refine ⟨lo,permitted,(p+1).factorization 2,(p+1).factorization w,(p+1).factorization z,
      positive,?_,?_,fun _ => zFloor⟩
    · exact odd
    · exact form
  have bound := WitegAllocatedMass.residual_abundance (fun p => OrdinaryProduct.strip w z (p+1))
    hL evenL hw.two_le poolDistinct (fun q h => (prime q h).two_le)
    (fun q h d => (Nat.dvd_prime (prime q h)).mp) ledger ready
  simpa only [stripped_iff_terminal hw hz] using bound

#print axioms stripped_iff_terminal
#print axioms ordinary_abundance

end WitegOrdinaryCapacity

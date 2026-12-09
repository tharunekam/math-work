import Repeated41CoverCutoff
import Repeated41RegisteredResidue

namespace Repeated41ForestSplit

/-- The complete supplier cover yields the registered case's lower bound
together with the same forest valuation witness. -/
theorem registered_cover_cutoff {P R binaryRoots repeatedRoots : List Nat} {a e : Nat}
    {w v : Nat → Nat} {children : Nat → List Nat}
    (nd : P.Nodup)
    (cover : P.Perm ((binaryRoots++repeatedRoots)++P.flatMap children))
    (known : P.Perm (core10++R))
    (pos : ∀ p ∈ P, 0<p)
    (rows : ∀ p ∈ P, p+1=2^(w p)*41^(v p)*(children p).prod)
    (decreases : ∀ p ∈ P, ∀ q ∈ children p, q<p)
    (binaryProduct : binaryRoots.prod=2^a+1)
    (repeatedProduct : 2*repeatedRoots.prod=41^e+1)
    (balance : (2^a+1)*(41^e+1)*num P = 2^(a+1)*41^e*P.prod)
    (twoOnCore : ∀ p ∈ core10, w p=Repeated41DyadicCutoff.v2 (p+1))
    (five : 5 ∈ binaryRoots)
    (coreChild : ∀ p ∈ core10, ∀ q ∈ core10, q ∣ p+1 → q ∈ children p)
    (residue : a%4=2) (no3 : ¬3∣a) :
    3646 ≤ a ∧ ∃ source : Nat → Supplier,
      (∀ q ∈ binaryRoots, source q = .binary) ∧
      (∀ q ∈ repeatedRoots, source q = .repeated) ∧
      (∀ p ∈ P, ∀ q ∈ children p, source q = .ordinary p) ∧
      674 ≤ weight v (P.filter (binarySide P.sum source)) := by
  have h := cover_cutoff nd cover known pos rows decreases binaryProduct repeatedProduct
    balance twoOnCore five coreChild residue
  exact ⟨no_three_cutoff h.1 residue no3,h.2⟩

end Repeated41ForestSplit
#print axioms Repeated41ForestSplit.registered_cover_cutoff
#print axioms Repeated41ForestSplit.sharp_residues

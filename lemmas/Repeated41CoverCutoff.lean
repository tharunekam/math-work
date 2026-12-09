import Repeated41ForestCutoff
import Repeated41UniqueSupplier

/-! Ten-prime lower bounds from the two lists of exceptional roots and a complete ordinary-prime cover. -/
namespace Repeated41ForestSplit

private theorem vertex_le_sum {P : List Nat} {p : Nat} (hp : p ∈ P) : p ≤ P.sum := by
  induction P with
  | nil => cases hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- A multiplicity-one cover constructs the parent assignment, gives the binary
valuation bound, and identifies a binary forest carrying at least 674 powers of 41. -/
theorem cover_cutoff {P R binaryRoots repeatedRoots : List Nat} {a e : Nat}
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
    (residue : a%4=2) :
    3642 ≤ a ∧ ∃ source : Nat → Supplier,
      (∀ q ∈ binaryRoots, source q = .binary) ∧
      (∀ q ∈ repeatedRoots, source q = .repeated) ∧
      (∀ p ∈ P, ∀ q ∈ children p, source q = .ordinary p) ∧
      674 ≤ weight v (P.filter (binarySide P.sum source)) := by
  obtain ⟨source,hs,ht,hp⟩ := has_supplier nd cover
  have h := global_cutoff (M := P.sum) (source := source) cover known pos
    (fun _ hq => vertex_le_sum hq) rows hs ht
    (fun p hP q hq => ⟨hp p hP q hq, decreases p hP q hq⟩)
    binaryProduct repeatedProduct balance twoOnCore (hs 5 five) coreChild residue
  exact ⟨h.2, source, hs, ht, hp, h.1⟩

end Repeated41ForestSplit

#print axioms Repeated41ForestSplit.has_supplier
#print axioms Repeated41ForestSplit.cover_cutoff

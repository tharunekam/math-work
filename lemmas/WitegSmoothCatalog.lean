module
prelude
public import WitegSmoothReconstruction
public import WitegCatalogPartition
@[expose] public section

namespace WitegSmoothCatalog
open WitegSmoothReconstruction WitegCatalogPartition

/-- Apply an actual catalog-coverage theorem to the prime support of p+1. -/
theorem split {w z p K I : Nat} {catalog : List Nat} (even : 2 ∣ p+1)
    (support : ∀ q, PrimeDivisors q → q ∣ p+1 → q=2 ∨ q=w ∨ q=z)
    (finite : ∀ {k i : Nat}, 1≤k → k≤K → i≤I → p+1=2^k*w^i → p∈catalog) :
    p∈catalog ∨ ∃ k i j : Nat, 1≤k ∧ p+1=2^k*w^i*z^j ∧ outside K I k i j := by
  obtain ⟨k,i,j,hk,rec⟩ := even_reconstruct even support
  rcases in_catalog_or_outside rec (fun hK hI h => finite hk hK hI h) with hit | miss
  · exact Or.inl hit
  · exact Or.inr ⟨k,i,j,hk,rec,miss⟩

theorem split5849 {z p : Nat} (even : 2 ∣ p+1)
    (support : ∀ q, PrimeDivisors q → q ∣ p+1 → q=2 ∨ q=5849 ∨ q=z)
    (large : 2100≤p) (ordinary : p≠5849) (prime : ∀ d, d ∣ p → d=1 ∨ d=p) :
    p∈WitegPruneRow5849.cfg.terminals ∨
      ∃ k i j : Nat, 1≤k ∧ p+1=2^k*5849^i*z^j ∧ outside 100 5 k i j :=
  split even support fun hk hK hI h => WitegCatalog5849.prime_mem hk hK hI h large ordinary prime

theorem split7873 {z p : Nat} (even : 2 ∣ p+1)
    (support : ∀ q, PrimeDivisors q → q ∣ p+1 → q=2 ∨ q=7873 ∨ q=z)
    (large : 2100≤p) (ordinary : p≠7873) (prime : ∀ d, d ∣ p → d=1 ∨ d=p) :
    p∈WitegPruneRow7873.cfg.terminals ∨
      ∃ k i j : Nat, 1≤k ∧ p+1=2^k*7873^i*z^j ∧ outside 100 5 k i j :=
  split even support fun hk hK hI h => WitegCatalog7873.prime_mem hk hK hI h large ordinary prime

#print axioms split
#print axioms split5849
#print axioms split7873
end WitegSmoothCatalog

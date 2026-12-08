module
prelude
public import WitegCatalog5849
public import WitegCatalog7873
@[expose] public section

namespace WitegCatalogPartition

/-- Exactly the three omitted strips in the geometric estimate. -/
def outside (K I k i j : Nat) : Prop :=
  0 < j ∨ (j=0 ∧ I<i) ∨ (j=0 ∧ i≤I ∧ K<k)

/-- Exponent reconstruction and a proved j=0 catalog supply the actual split. -/
theorem in_catalog_or_outside {w z p K I k i j : Nat} {terms : List Nat}
    (value : p+1=2^k*w^i*z^j)
    (catalog : k ≤ K → i ≤ I → p+1=2^k*w^i → p ∈ terms) :
    p ∈ terms ∨ outside K I k i j := by
  by_cases hj : j=0
  · by_cases hi : i≤I
    · by_cases hk : k≤K
      · exact Or.inl (catalog hk hi (by simpa [hj] using value))
      · exact Or.inr (Or.inr (Or.inr ⟨hj,hi,by omega⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hj,by omega⟩))
  · exact Or.inr (Or.inl (by omega))

/-- The finite branch is membership in the exact arithmetic-row catalog. -/
theorem split5849 {z p k i j : Nat} (positive : 1 ≤ k)
    (value : p+1=2^k*5849^i*z^j) (large : 2100 ≤ p) (ordinary : p ≠ 5849)
    (prime : ∀ d, d ∣ p → d=1 ∨ d=p) :
    p ∈ WitegPruneRow5849.cfg.terminals ∨ outside 100 5 k i j :=
  in_catalog_or_outside value fun hk hi h =>
    WitegCatalog5849.prime_mem positive hk hi h large ordinary prime

theorem split7873 {z p k i j : Nat} (positive : 1 ≤ k)
    (value : p+1=2^k*7873^i*z^j) (large : 2100 ≤ p) (ordinary : p ≠ 7873)
    (prime : ∀ d, d ∣ p → d=1 ∨ d=p) :
    p ∈ WitegPruneRow7873.cfg.terminals ∨ outside 100 5 k i j :=
  in_catalog_or_outside value fun hk hi h =>
    WitegCatalog7873.prime_mem positive hk hi h large ordinary prime

#print axioms in_catalog_or_outside
#print axioms split5849
#print axioms split7873
end WitegCatalogPartition

import PrimePartial

-- This review states the result directly in terms of adjacency and its neighbor bijection.
theorem independently_reviewed_prime_interval {p n k : Nat}
    (pOdd : p%2=1) (pPrime : Ramsey552.PrimeRuler.PrimeDivisor p)
    (kEven : k%2=0) (kTwo : 2≤k) (lo : (k+1)*p≤n) (hi : n≤p*p) :
    ∃ g : Ramsey552.EdgePentagons.Graph (Fin n), ∀ x,
      ∃ f : Fin k → Fin n, (∀ i j, f i=f j → i=j) ∧
        (∀ y, g.adj x y ↔ ∃ i, f i=y) :=
  Ramsey552.PrimePartial.possible kTwo kEven pOdd pPrime lo hi

#print axioms independently_reviewed_prime_interval

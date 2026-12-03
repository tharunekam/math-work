# Independent aligned semiprime height review

**PASS for ordinary mathematics, exact source/API review, and transport. No compilation claim.**

Source SHA256 `a748564a607527cfadc9149bff59117243c226895ebb2bb1ec4a409b60292174`; guard `973e2eb4802b7cc13332d5fa87ce274785fcf26116824130215236b7f819b01d`.

The actual source contains all eight prime-depth witnesses and all28 required pairwise coprimality power proofs, with matching bases and exponents. The explicit `Nat.Coprime.pow a b proof`, `mul_left`, and `mul_dvd_of_dvd_of_dvd` argument orders were checked against [the official Init.Data.Nat.Coprime documentation](https://leanprover-community.github.io/mathlib4_docs/Init/Data/Nat/Coprime.html).

The product of these eight powers divides N+1 and is strictly larger than L^8. The normalization equation then forces pq>=L^7. If p<=4L^2, the ratio bound gives pq<2cp^2<=32L^5<L^7, a contradiction because L>=19. This verifies the stronger uniform component bound without assuming primality ofp orq. The named guard is exact and the original bytes remain unchanged.

# Finite-field square Ramsey verification

The target is the classical Parsons formula for every prime power q = p^n with n positive. The native conclusion uses `SimpleGraph.graphRamsey` and the platform's `cycleGraph 4` and `completeBipartiteGraph (Fin 1) (Fin (q*q))`. The construction gives q²+q vertices and q explicit distinct red neighbors at each vertex. Field cancellation proves uniqueness of common neighbors, and the accepted cardinality and Ramsey bridges supply the lower bound. The accepted `SquarePlatformRamsey.upper` gives the upper bound for every integer q≥2.

The source `FiniteFieldPolarity.lean` generalizes the accepted `ApexAmbient` graph argument to arbitrary field coordinates. The `GaloisField` instantiation appears separately in `PrimePowerSquare.lean`. The original accepted prime construction and its raw artifact remain pinned as dependencies. A successful fresh import with the three named declarations and permitted axioms is the acceptance condition for this extension.

The workflow independently checks original archive 15953549403 from run 47550458001, including all member digests, 67 original Git source objects, 19 square sources and both fresh declaration lists. It rebuilds the import closure of the two new modules against Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, then separately imports and prints the axioms of each new declaration. The full original archive, exact source and exit status of every command accompany the result.

T. D. Parsons proved both f(q²)=q²+q+1 and f(q²+1)=q²+q+2 in *Ramsey Graphs and Block Designs. I*, Transactions of the American Mathematical Society 209 (1975), pp. 33–44. This packet formalizes the square statement. [Original article](https://www.jstor.org/stable/1997368)

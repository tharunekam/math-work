# Remaining construction work

A 133-point example would give an S(2,6,66) not isomorphic to the three supplied by Krčadinac. Test any new candidate against the necessary external-plane projections before searching its root-plane decorations. CONSTRUCTION.md gives the exact counts and the full finite test.

As one possible way to derive a different direction design, we tested all elementary two-point switches of the three known inputs. For points a,b, set aside their common block. The twelve other blocks on a and the twelve on b form a bipartite graph joining two blocks when they have a point in common. On any component one may swap a and b in all its blocks. For a third point x, its two affected incidences with a,b then either swap together or both remain unchanged, so every pair multiplicity is preserved. Switching all components is simply relabelling the two points. In all three designs, every one of the 2,145 graphs was connected, so a nontrivial component switch provides no new candidate. The check-projections.py run also verifies this calculation.

A viable next input is an inequivalent direction design from a different trade or construction, with an admissible projection through every pair. The original problem also allows geometry parameters other than (133,3,13). No full model or unrestricted impossibility proof has been established by this run.

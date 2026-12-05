# Order-five symmetry on nine vertices

Every integral-acyclic three-complex on nine vertices whose tetrahedron family is preserved by a single five-cycle has a same-dimensional integral-acyclic extension with complete two-skeleton. Its lower faces need not be invariant. The signed-basis criterion and the necessary field-homology conditions are proved in [the order-seven argument](PROOF.md).

The group fixes four vertices. Of the 126 tetrahedra, just the one supported on those four fixed vertices is fixed, and the remaining tetrahedra form 25 orbits of size 5. There are 2²⁶ possible invariant top families. Multiplications of the cyclic coordinate and permutations of the four fixed vertices reduce these families to 1,475,072 relabeling classes in the primary enumeration.

| Independent labeled replay | Families |
| --- | ---: |
| Top boundaries dependent over F₂ | 64,680,088 |
| More compulsory triangles than 28 plus the number of tetrahedra | 1,777,674 |
| Compulsory second homology over F₂ | 38,220 |
| Integral unit minor from successive singleton rows | 612,690 |
| Top boundaries dependent over F₅ | 192 |
| Total | 67,108,864 |

The final four masks in the primary search are 38196, 38204, 103224 and 103256. Each is a reclassification orbit of size 48. The first has 35 top faces and mod-five boundary rank 34; the other three have 40 top faces and rank 39. Each dependence was computed again using all 84 signed triangle coordinates by the independent checker.

The C++ program traverses the binary tree of all orbit selections directly. Each step extends a binary column basis in the full triangle chain group. A dependent prefix certifies every completion of that prefix as impossible, regardless of the later orbit choices. The other checks use full triangle and edge incidence, singleton rows, and signed elimination modulo five. No relabeling quotient is used in that replay.

```sh
node order-five.js > first-five.json
python3 five-residual.py first-five.json
g++ -O3 -std=gnu++20 -Wall -Wextra five-independent.cpp -o five-independent
./five-independent
```

Both enumerations completed. The C++ replay reported zero unresolved families and exited zero. This research classification has an exact finite checker. The unrestricted official Lean proof is still open.

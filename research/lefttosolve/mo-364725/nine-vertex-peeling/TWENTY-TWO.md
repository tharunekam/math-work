# The 22-tetrahedron boundary on nine points

Every three-dimensional integral-acyclic original with nine vertices and at most 22 tetrahedra admits a same-vertex integral-acyclic extension with a complete two-skeleton. The general off-apex dependency bound and the source of complete free-ridge peeling through 22 are in PROOF.md.

If f=22, the sum of the nine residual off-apex counts is at most 5·22−15=95. Thus some apex has at most ten residual off-apex tetrahedra. W01 handles at most nine. When ten remain, the number of caps at the apex is at most 22−10=12. A disconnected residual splits the kernel into blocks of corank at most nine as in PROOF.md. In the connected case each exposed triangle of H must be covered by a cap, and every additional blocked shared row also consumes one cap. The primitive-rank-ten chart is among the following exhaustive tests.

## Exact run

The three committed programs at `fdbe70b507d650166873cea44a5e38a4ac8a6684` were compiled with `g++ -std=c++17 -O3`. They were run as a streaming pipeline, with every process required to succeed:

```console
$ set -o pipefail
$ ./apex_residue 12 | ./canonicalize | ./physical_minors 12
visits=114805268 presentations=2184466
presentations=2184466 isotypes=6720
isotypes=6720 unit=288339 nonprimitive=2565 rank_deficient=486211 unresolved=0
```

The row-family counts are per physical isomorphism representative. Every full-rank primitive row family in the allowed range contains ten actual triangle rows whose determinant is ±1. Reinstating the removed singleton pivots gives the required prescribed-apex completion of the original X. This is a computationally certified ordinary proof. The unrestricted original is open.

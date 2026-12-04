# Compact quartics for the three residual matching classes

In the degree-fifteen unordered-pair field of the coefficient-two, root-class-seven case, the five known Mordell–Weil generators span a two-saturated subgroup. Their classes have codimension two in the seven-dimensional matching part of the two-Selmer group. The three models in small_quartics.json represent the three nonzero cosets. Their mutual Cassels–Tate pairing was determined separately in the Fisher local packet.

Each entry gives the five coefficients of a binary quartic in order of increasing power of X. Each coefficient is written as a positive denominator and a numerator vector in the integral basis pairnf.zk of the fixed field defined in pair.gp. Thus its equation is

    W² = c₀ Z⁴ + c₁ X Z³ + c₂ X² Z² + c₃ X³ Z + c₄ X⁴.

| Matching class | Digits in the largest numerator entry | Digits in the largest denominator |
|---:|---:|---:|
| 8404992 | 15 | 14 |
| 10649644 | 19 | 16 |
| 2277420 | 14 | 12 |

For each row the original conic point and Fisher normalization are in matching-pairing/verified. Let U be the product of that row's matrix from matching-pairing/fisher-local/charts.gp and its matrix from model_charts.gp. Both matrices are given in row-major order in the same integral basis. The exact identity is

    g_compact(X,Z) = g_original(U·(X,Z)) / det(U)².

Consequently a point on the compact quartic gives a point on the original normalized quartic by applying U to the parameter pair and multiplying W by det(U). The elliptic covering map and its ordinary exceptional-point extension are as in GIVEN_CLASS_10649644.md and its checked polynomial identities. A point on one of these covers would realize the corresponding class, independently of the five existing directions. Finding points on two distinct listed covers would give rank at least seven. The prior upper bound for the matching part alone does not give an upper bound for the full Mordell–Weil group.

The certificate verify_models.py reconstructs the original conics and their Fisher data, checks that the matrices are invertible, applies their product, and verifies every displayed coefficient. The same computation checks the invariant and marked cubic-covariant identities after substitution. The discovery used archimedean reduction in the rank-thirty integral parameter lattice. No numerical reduction data or class-group assumption enters the exact coordinate verification.

With the PARI 2.17.2 runtime library path set, run python3 verify_models.py --gp /absolute/path/to/gp. Its stdout reproduces model_replay.json.

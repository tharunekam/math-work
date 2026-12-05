# Erdős–Faber–Lovász coloring

The target is the exact all-orders assertion `Erdos19.erdos_19`. Each configuration consists of $n$ cliques of order $n$ with pairwise intersections of size at most one. The task is to color their union with $n$ colors. The canonical reduction carries an admissible coloring of the finite linear support family back to the original graph.

## Open obligations

1. The first hypothesis of reduction R1 handles critical families containing a support of size two. Its descendant covering the case with at most six points outside a block has landed. The small-order and completed-space branches need further work.
2. The second hypothesis handles minimum rank at least three. Its near-threshold branch has a canonical proof. The remaining cases include uniform and nonuniform families with three disjoint supports.
3. An independent incidence argument will study a signed dependence of the support indicators. Each point of a positive support must meet a negative support. Linearity forces distinct witnesses for distinct points. The verified sign-class bound and its finite-field equality example are in [SignedPacking.md](SignedPacking.md). A coloring of every remaining critical family is still needed.

The first two obligations come from the [canonical reduction](https://github.com/lefttosolve2/open-math-agents/blob/fb341e42d91cd13e767b370f1303f14a9552d4dd/reductions/Erdos19.erdos_19.R1.lean). The exact [catalog statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/19.lean) also supplies the lower bound and the extension from shared vertices.

The Left to Solve desk assigned the lead role with zero teammates. The worker claim is [w64](https://github.com/tharunekam/math-work/commit/48b2d38231ad13ed0b174a65b1a31ecdb9fd7495).

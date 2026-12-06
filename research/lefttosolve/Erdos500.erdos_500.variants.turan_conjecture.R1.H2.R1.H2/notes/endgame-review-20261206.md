# W390 endgame source review

This review concerns the registered target `Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2`. The reviewed worker revision is `52bd863137f183044088cc769dbf9b293e50181e`. The source review found no concrete statement mismatch, circular dependency, arithmetic defect, or additional type/API correction in the four modules below. Native Lean verification was pending at the review observation on 6 December 2026 at 00:23 UTC.

## Exact source binding

Each SHA-256 below matches the corresponding entry in the revision's candidate binding. That binding identifies a 194,726-byte assembled proof with SHA-256 `5aa9bbe25f7fda6c005b3668bc4be32e1dc143406f55b2f7233eca7afdcc2e99`. The binding file itself has SHA-256 `c94f077c6cde895d101ed44b0f680b498d09b9eb52b1661ec27373f1f6116a17`. [Candidate binding](https://github.com/tharunekam/math-work/blob/52bd863137f183044088cc769dbf9b293e50181e/research/lefttosolve/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2/candidate-binding.json)

| Module | UTF-8 bytes | SHA-256 |
| --- | ---: | --- |
| W390Bounded.lean | 9,419 | `a1cb82c847bc67aea69c0a79093323703b9c470e9e37f2500cadd462bb8718b4` |
| W390RefinedTable.lean | 3,666 | `c6f7c568faa28f5cec34d3195baf2b752f635d40a1ab6d928593e6b1ab9f856d` |
| W390RemovalProof.lean | 5,031 | `3535f286e791512aacd080d0389f38e45766c44cd19cf0cf3a7f9d849ee6afc7` |
| W390Canonical.lean | 1,027 | `317a89475d3f9b84fd64479e55d15bc1a6fd81017000bc3fdd2340ac6010edee` |

The current `W390Bounded.lean` source differs from the earlier SHA-256 `1954b5c5ea438e6d723744a7c3baa0cad2fa3cb96848dbb551e63ca479b2be27` by removing the unused `or_left_comm` argument at line 55. Its `error_scaled` argument is unchanged.

## Registered statement

The canonical parent reduction was read at upstream revision `260fbde34199a7986dcd064a35a76cee9e7cf80b`. Its 3,911 raw bytes independently hash to Git blob `150353c688c29e9b982a757a21896730c6c98c3d` and SHA-256 `a3aec45f1cb7fe08bab898a2d4c164de9c6f05a0876d27878ec6dae4eabfa4f4`. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/260fbde34199a7986dcd064a35a76cee9e7cf80b/reductions/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.lean)

`W390Canonical.simultaneous_induced_removal` agrees with the literal registered `OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1.H2` after renaming the input and output graph variables. Both quantify over every real $\eta>0$, choose one real $\delta>0$, and then require the conclusion for all sufficiently large $n$ and every eligible input graph on `Fin n`. Both require uniform triples, tetrahedron-free input, and the exact bound on four-sets inducing one edge. Both produce uniform triples with neither tetrahedra nor a one-edge four-set, and bound the sum of deletions and insertions by $\eta\binom n3$. The definition `W390.singleFour` unfolds to the exact `powersetCard 4` filter in H2.

## Approximation constants

In `W390Bounded.lean`, the private `error_scaled` lemma converts the natural-number error inequality to
$$
S\le n^{k+l+3}\left(
256k\delta+\frac{4r}{n}+\frac1{l+1}
+2\left(1-\frac rn\right)^k\right).
$$
The premises $n>0$, $k>0$, and $r\le n$ justify the divisions, the exponent $k-1$, and the cast of the truncated natural subtraction $n-r$.

The parameter bound $|P|\le n/[8(k+l+1)]$ implies $2(k+l)|P|\le n$. The finite averaging proof retains at least half of all primary/secondary sample pairs. The total expected prediction loss is at most $\varepsilon n^3/4$, so it selects good samples with loss at most $\varepsilon n^3/2$. The block-predictor error contributes at most the other $\varepsilon n^3/2$. Sampling uses all functions from `Fin k` and `Fin l`, allowing repeated vertices throughout. The general averaging lemma also handles $k+l=0$. Its use in the approximation theorem has $k>0$.

The approximation application uses the uniformity, tetrahedron-free, and small-singleton-count hypotheses supplied by the target. It obtains the exceptional pivot set and row covers from the parameter theorem and charges bad ordered witnesses through the singleton count. It introduces no global `CleanLaw` assumption on the input graph.

## Removal constants and uniformity

Set $\varepsilon=\eta/32$ in the approximation theorem. Its outputs $K,\delta_0,N$ depend only on $\eta$. Choose an integer
$$
A>\frac{8(9K+3)}{\eta},\qquad D=A+K+1.
$$
Then $K<D$ and $9K+3<\eta D/8$. For $n\ge2D$, put $s=\lfloor n/D\rfloor$. The proved block bounds are
$$
s>0,\qquad Ks<n,\qquad Ds\le n\le2Ds.
$$

Balanced refinement gives $|E|\le Ks$ and maximum class size $M=s+Ks$. The table-change bound therefore yields
$$
R\le\frac{\eta}{32}n^3+3n^2Ks.
$$
Consequently the exact error hypothesis of `repair_of_balanced_table` follows with positive slack,
$$
\begin{aligned}
2R+3n^2M
&\le\frac{\eta}{16}n^3+(9K+3)n^2s\\
&\le\frac{3\eta}{16}n^3
<\frac{\eta}{4}n^3.
\end{aligned}
$$

Define
$$
\delta_1=\frac1{8(2D)^4},\qquad \delta=\min(\delta_0,\delta_1).
$$
For the singleton-four count $b$, the inequalities $\binom n4\le n^4$ and $n\le2Ds$ give $b\le s^4/8$. Thus $4b\le s^4/2<s^4$, which is the exact strict bad-set hypothesis of the balanced repair theorem.

The final eventual threshold requires $n\ge N$, $n\ge2D$, and $n\ge6$. These bounds supply all host-size and positivity conditions. The chosen $\delta>0$ and threshold remain independent of $n$ and the input graph. This review uses the stated interface of the representative-selection and repair chain.

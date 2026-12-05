# A uniform radius of 4/105 for the 1,776 Vega13 anchors

Every explicitly registered N3 center has a sparse half throughout its closed \(L^1\) ball of radius \(4/105\) in the unit probability simplex. The ordered graph energy bound is \(1/25\). The 1,776 individual certified radii range from \(4/105\) to \(213/1300\), with median \(892321/9625500\). The common radius is \(1210/441\) times the previously Lean-certified radius \(42/3025\). The original graph equivalence carries the assertion to each admissible Vega13 weight inside these neighborhoods.

## Clipping a witness with excess mass

Write \(Q(x)=\sum_{i,j}A_{ij}x_ix_j\), where \(A\) is the symmetric loopless Vega13 adjacency matrix. Let \(w,v\) be nonnegative unit vectors, and let \(0\le u\le w\), \(\sum_i u_i=M>1/2\), and \(Q(u)\le1/25\). Set \(a_i=\min(u_i,v_i)\). Then
\[
\sum_i(u_i-a_i)
=\sum_i(u_i-v_i)_+
\le\sum_i(w_i-v_i)_+
=\tfrac12\lVert w-v\rVert_1.
\]
The last equality follows by summing the positive and negative parts of \(w-v\), whose total is zero. If \(\lVert w-v\rVert_1\le 2M-1\), then \(\sum a_i\ge1/2\). The explicit witness \(t=a/(2\sum a_i)\) has mass \(1/2\) and satisfies \(0\le t\le a\le v\). Every graph coefficient is nonnegative, so \(Q(t)\le Q(u)\le1/25\). The same construction works anywhere in the larger region \(\sum_i\min(u_i,v_i)\ge1/2\).

The table certifies \(M\ge109/210\) for every center. Twice this lower bound minus one is exactly \(4/105\). The construction uses only the center, its table row and the new capacities. It also applies to vectors satisfying the extra admissibility hypotheses in the original theorem.

## Computing the sharp bound furnished by witness mass

For each center, maximize \(\sum_i u_i\) subject to \(0\le u\le w\) and \(Q(u)\le1/25\). Compactness gives a maximizer. If two coordinates of a feasible vector lie strictly between their lower and upper bounds, transfer an amount \(h\) between them, keeping total mass fixed. The coefficient of \(h^2\) in the energy is \(-2A_{ij}\le0\). One of the two endpoints of the permitted interval therefore has energy no greater than the starting point and puts at least one more coordinate on a bound. Repeating gives a vector of the same mass and no larger energy with at most one fractional coordinate.

Write the integral center as \(w=c/D\). For a subset \(S\) of fully used positive coordinates and an additional coordinate \(p\notin S\), set \(q_S=2\sum_{\{i,j\}\subset S,\,ij\in E}c_i c_j\) and \(n_{S,p}=\sum_{i\in S,\,ip\in E}c_i\). With \(x\in[0,c_p]\) units at the pivot, the ordered energy becomes \((q_S+2n_{S,p}x)/D^2\). When \(25q_S\le D^2\), the maximal feasible pivot is
\[
x=\begin{cases}
c_p,& n_{S,p}=0,\\
\min\{c_p,(D^2-25q_S)/(50n_{S,p})\},&n_{S,p}>0.
\end{cases}
\]
Exhausting these vertex patterns gives the exact maximal mass for the specified class of certificates. A separate implementation checked each proposed optimum by ruling out every strictly larger feasible mass. Across all centers it traversed 8,471,552 full subsets. Among the 2,138,320 energy-feasible full subsets, 854,485 pivot comparisons required an explicit strict-increase cutoff. All 1,776 maximizing witnesses attain ordered energy exactly \(1/25\).

The mass estimate also gives the exact clipping radius for each selected envelope on the full simplex. Let \(S\) consist of its saturated positive coordinates. In every table row, \(u(S)>M-1/2\) and some coordinate lies outside \(S\). Move \(M-1/2+\varepsilon\) mass from \(S\) to its complement. Since \(u_i=w_i\) on \(S\), the clipped mass falls below one half for arbitrarily small positive \(\varepsilon\). This proves sharpness for clipping that specific envelope. The perturbed point can have other sparse-half witnesses.

## The limiting center

The unique limiting row has zero-based index 1694. Its integral center and an optimal witness in the same units are

\[
c=(0,36,0,4,10,34,26,22,34,2,14,6,22),\qquad
Du=(0,36,0,0,0,0,26,22,0,2,14,6,3),
\quad D=210.
\]

The witness has integral mass 109. Its ordered edge sum in integral units is 1,764, and \(25\cdot1764=210^2\). The maximizing row 1469 has radius \(213/1300\). At least 1,753 centers reach radius \(1/20\), 1,287 reach \(2/25\), and 636 reach \(1/10\).

## Reproduction

The four integer columns of `envelopes.tsv` specify the saturated bit mask, the pivot, and its numerator and denominator in units of the original center denominator. Rows follow the exact order in the original Lean source. A pivot value of 13 means that there is no additional coordinate. The table occupies 27,167 bytes and has SHA-256 `009d2889b8643dbf70ee8ea3dacd6e3a012f04fefaccc9b8e692625b79c8445e`.

From this directory, the independent replay runs with

```sh
python3 -S replay.py ../H1N3AnchorNumbers.lean envelopes.tsv /tmp/envelope-replay.json
```

The Python verifier reads the original center literals and their actual ordered edge polynomial. The separate C++ verifier recomputes the cost and all upper-bound comparisons using integer arithmetic. The original source bound is checked against the accepted GitHub run 47512971080. Its pinned SHA-256 is `4f81c39f2c30103de6e2768cb8c9bf1824f0d255f487148c93b5ff18cbb0a4f7`.


A local Lean 4.33.1 kernel checked the complete finite numerical certificate. The theorem `W113N3Envelope.all_envelopes_valid` proves the center mass, coordinate caps, witness mass bound and ordered energy bound for all 1,776 rows and prints an empty axiom set. Its compiled module is 13,048,136 bytes. The separate limiting-row module also reports an empty axiom set for its energy and radius equalities. The clipping argument above supplies the real-variable conclusion. The original-graph theorem at radius \(42/3025\) has the separate hosted native receipt from run 47512971080.

The native numerical source can be reproduced without Mathlib from the accepted numbers and the compact table.

```sh
python3 -S emit_natural_certificate.py ../H1N3AnchorNumbers.lean envelopes.tsv /tmp/AllEnvelopes.lean
cd /tmp
lean -j1 -DautoImplicit=false -o AllEnvelopes.olean AllEnvelopes.lean
```

To regenerate the pointwise optimum and table, run `python3 -S exact_envelope.py ../H1N3AnchorNumbers.lean ../AnchorBridge.lean /tmp/optimal.json --table /tmp/envelopes.tsv`. The independent replay rejects both a cost-infeasible increase at the limiting anchor and a feasible but suboptimal decrease at another anchor.

The archived numerical sources, both verified .olean modules and complete native logs are retained in `numerical-native.tar.xz`. Its SHA-256 is `ab3e0218cdac0835097dc9fa8371fe966b784f73c13e3bca95cb31fa77435f52`. The replay receipt and native module hashes are in `upper-replay.json` and `numerical-native.json`.

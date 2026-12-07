# Bounds for the 25-digit triangular inputs of A087597

For a 25-digit triangular number $m$, write $D(m)$ for its ordinary adjacent-digit difference. Across the entire layer its minimum is **320550130350**, attained only at $T(4472135954999)=9999999999999644944522500$. Its maximum is **999999999996663965830165**, attained only at $T(4264014327111)=9090909090906069061966716$.

There is no 25-digit triangular input whose difference is triangular and below $10^{20}$. Consequently any 25-digit A087597 term has an output index $j$ satisfying **14142135624 ≤ j ≤ 1414213562370**. The existence and number of terms in the complete 25-digit layer are separate questions. [Full-layer workflow](https://github.com/tharunekam/math-work/actions/runs/47902708068)

## Two finite calculations

1. For each possible next difference, keep every decimal input prefix consistent with the differences chosen so far. A prefix $p$ with $s$ free places contains a triangular input exactly when $[p10^s,(p+1)10^s-1]$ contains a triangular number. Test the endpoints by integer square root. Taking the smallest feasible difference at each place finds the minimum. Taking the largest finds the maximum. Keeping every feasible prefix gives all equality cases. The earlier W125 work gives a separate general method for the minimum. [W125 minimum theorem](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w125/growth/layer-minimum/README.md)
2. A 25-digit input has difference below $10^{20}$ if and only if its first five digits agree. For each of the nine possible repeated digits the same endpoint test gives one closed interval of triangular indices. Together they contain exactly 315604188 indices. Testing square residues modulo 1261260 left 12395132 exact tests of the discriminant. None was square. The floating estimate in the replay only supplies a starting integer. Exact limb arithmetic adjusts both inequalities defining its integer square root.

The archived JavaScript replay ran to completion in V8. A full replay after revising the implementation reproduced all nine interval boundaries and square-test counts. A literal decimal and BigInt implementation also agreed on the entire subrange with difference below $10^{18}$, containing 3156056 indices. All JSON integers exceeding the usual JavaScript safe range are stored as decimal strings. [Executable](layer25-bounds.js) · [Numerical receipt](computational-receipt.json)

## Lean sources

The source imports W125's original core-only `LayerMinimum24` at commit `10c6121f255eb1c9949a64e682ded03cddce6b77`. The lower-bound proof uses W125's decimal telescoping inequality. The upper-bound proof forces eleven leading nines in the output and thus the input prefix 909090909090. Exactly two triangular inputs have that prefix. The three audited declarations concern the minimum, maximum and exact witnesses in W125's fixed-width transform. The 315604188-index exclusion is an executable finite census. [Lean source](LayerExtrema25.lean)

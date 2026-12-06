# Strict sparse halves from the original registered C01 and C05 certificates

Consider a weighting in either original pentagon-light region C01 or C05, with all its original cone constraints, and normalized total one. If its positive support contains any of the nineteen forbidden nine-vertex Andrásfai patterns, then some original real half has unordered cost strictly less than \(1/50\). This proves strictness in these two registered regions for **arbitrary** capacities on all 120 residual supports. On the other 8,072 supports the previously proved equality characterization already applies.

The proof uses the actual positive-coefficient decompositions in the original endpoint-mixture certificates. It uses no sampling of capacities and imposes no equality or symmetry on individual weights.

## From weak bounds to equality equations

On one terminal cone let \(L_i(w)\ge0\) be its original linear inequalities. The exact registered identity is a positive weighted average of the endpoint margins \(1-50E(s)\), expressed as a sum of nonnegative generators. In C01 and C05 the selected terms are positive rational multiples of \(L_i(w)L_j(w)\). The 34 C01 leaves use 467 endpoint policies and 2,617 positive product terms. The 19 C05 leaves use 265 endpoint policies and 1,469 positive product terms. The original checker verifies each endpoint box, normalizes the policy weights and compares all 91 coefficients of the degree-two identity on every leaf.

If every original half had cost at least \(1/50\), the weighted average would be at most zero. Its nonnegative representation would therefore vanish. Every product of strictly positive coefficient then gives the necessary disjunction \(L_i(w)=0\) or \(L_j(w)=0\). A diagonal product forces its factor to vanish.

Fix the nine mandatory positive coordinates of one obstruction \(F\), leaving all thirteen coordinates present and the other four merely nonnegative. The finite rational elimination is as follows.

1. Reduce all original linear forms modulo the span of the equalities already forced, by integer row operations. The free variables remain original nonnegative coordinates. A reduced row with all coefficients nonnegative and a positive coefficient at one of the mandatory positive coordinates is strictly positive. A nonpositive row with a negative coefficient at such a coordinate is strictly negative.
2. A negative cone row or an identically zero mandatory coordinate contradicts the hypotheses. If both factors of a required zero product are positive, the branch is likewise impossible. If just one is positive, force the other to zero.
3. If some product still has two undetermined factors, examine both possibilities by adjoining each factor equation in turn. Every surviving possibility must be excluded. A branch whose necessary conditions remain consistent is explicitly reported as unresolved.

The two trees close on all 1,007 original leaf/positive-core combinations. The independent stronger enumeration sets each of the 120 supports exactly and closes all 6,360 leaf/support pairs. The complete correspondence between these 120 masks and supersets of the nineteen obstructions is checked across all 8,192 masks.

| Original region | Original leaves | Mandatory-core exclusions | Exact-support exclusions |
| --- | ---: | ---: | ---: |
| C01 | 34 | 646 | 4,080 |
| C05 | 19 | 361 | 2,280 |

## Quantitative consequence

Let \(\mu=\min_{i\in F}w_i\) for any mandatory nine-core \(F\). The same argument gives a uniform defect of order \(\mu^2\). One explicit, deliberately coarse constant from the original coefficient bounds is
\[
 m(w)\ \le\ \frac1{50}-\frac{\mu^2}{12{,}500{,}000\cdot200^{28}} .
\]

To see this, scale by \(\mu\) so all mandatory coordinates are at least one. For each positive product choose its smaller nonnegative factor. Minimize a variable \(\varepsilon\ge0\) subject to all chosen factors being at most \(\varepsilon\), all original homogeneous cone inequalities, and the nine lower coordinate bounds. The current scaled weighting is feasible. A zero optimum would satisfy exactly the impossible equality system proved above. This pointed linear program in fourteen variables attains its minimum at a vertex: its recession space contains no line because all coordinates and \(\varepsilon\) are nonnegative. Every row and right-hand side is integral. The maximum absolute original row entry is 39, and every constraint has Euclidean norm below 200. Cramer's rule and the determinant bound give a denominator at most \(200^{14}\) for the positive optimum. Some chosen factor is therefore at least \(200^{-14}\), and both factors of that product are at least as large. All positive product coefficients in these two original certificates exceed \(1/250{,}000\). Rescale, then divide the weighted margin by 50 to obtain the displayed estimate.

Run `python3 verify_strict_regional_products.py --exact-supports` next to this note. It binds the two untouched original packets by SHA-256, calls the original weak-certificate verifier, and checks the additional homogeneous equality conditions. This result concerns C01 and C05. It does not establish strictness throughout a different region.

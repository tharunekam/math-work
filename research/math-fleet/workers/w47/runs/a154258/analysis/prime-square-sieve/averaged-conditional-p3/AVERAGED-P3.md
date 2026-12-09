# Averaged restricted remainder criterion for conditional P3

W47, 2026-12-09 UTC. This is a written conditional strengthening of b711cbdb6a3e3e04987911a9026d20bbd1caa2ce, retaining the fixed-progression geometry and inherited analytic estimates in 495d1eb69a7fd1d22e555d27e59646f4e58deb51. It is not a new prime-distribution theorem, a Lean proof, or a resolution of the root/H1/H2.

## 1. A genuinely weaker sufficient distribution input

Fix q and a reduced residue b0 as in FIXED-PROGRESSION-P4. For each eligible supplied u<=X^epsilon, let D_u be the retained deep competing rectangle of distinct displacements d=v-u after the fixed period and exceptional-character deletions. N_u=|D_u| is uniformly comparable to log^2 X. Write M=pi(2X;q,b0)-pi(X;q,b0), V_d=V_d(X^a) and R_d(k) for the exact prime-root count error defined in HYBRID-P3. The protected small primes and the bound g_d(p)<=2/(p-1) give V_d >> (log X)^(-2) uniformly. For given A,a,c, put rho=.0001 and let K_X consist of squarefree k coprime to q, k<=X^(A+rho), with at most one factor exceeding X^a and none exceeding X^c.

It is sufficient to assume, uniformly over the supplied u,
    
    (1/N_u) sum_{d in D_u} [ 1/(M V_d) * sum_{k in K_X} tau(k)^K |R_d(k)| ] = o(1)

for a sufficiently large fixed K covering the inherited vector-sieve coefficient bounds. In particular the stronger averaged estimate with normalization X/log^C X for all fixed C suffices. The previous pointwise restricted remainder hypothesis implies this, but the converse is not required: individual displacements may have large errors. Uniformity here is over supplied u, not over d inside a rectangle. No claim is made that existing distribution results prove the average.

Indeed the prime-argument lower term and the marked-prime upper terms through X^c in HYBRID-P3 have total absolute error for each d at most a fixed multiple of E_d=sum_{k in K_X} tau(k)^K |R_d(k)|. This follows from the disjoint small/large supports and uniqueness of the marked prime, with the fixed constant 4-2.0001/b in the lower term. The integer Selberg contribution above X^c retains its uniform o(M V_d) error, and the character-measure and model-transfer errors are uniformly bounded by the fixed eta used in the certificate. Thus, on summing the weighted survivor count divided by M V_d over d, the distribution error divided by N_u is o(1). All main terms give the same certified positive margin. No uniform lower bound per displacement is needed.

To spell out the transfer, let W_d(m) be the Richert weight times the sieve survival indicator, using 4-2.0001/b minus the marked-prime weights as in HYBRID-P3. Then
    (1/(M N_u)) sum_m sum_d W_d(m)/V_d >= margin-o(1).
Remove squareful residuals using the inherited uniform o(M V_d) bound, charging at most the bounded positive part of W_d. Dropping nonpositive W_d only raises the sum. Every remaining positive term has Omega(r)<=3 and P^-(r)>X^a. Since W_d<=4, for Z(m)=(1/N_u)sum_d 1{qualifying residual}/V_d we get E Z >= (margin-o(1))/4. The inherited fixed-progression two-candidate upper sieve at a sufficiently small fixed power gives E Z^2=O_q(1), independent of the additional remainder assumption. Cauchy-Schwarz yields Pr(Z>0)>= (E Z)^2/E Z^2, a uniform positive constant. The old exceptional-root privacy deletion has probability o(1); alternatively its weighted contribution is bounded by (E Z^2)^(1/2) Pr(exception)^(1/2). The original geometry ensures the residual is odd, globally nonaxis and below m^2 but above (m-1)^2. Thus the original per-supplied-offset positive-proportion conclusion follows under this average-only hypothesis.

The same argument works after deleting any fixed positive fraction less than one of the candidate displacements (provided a fixed positive fraction remains), even if the choice depends on their errors: the remaining error sum is no larger than the full nonnegative sum and the cardinality loss is a fixed factor. Main terms remain uniform; the normalized second moment is bounded by the original one times the square of that factor. This is deterministic candidate deletion, not arbitrary deletion depending on m. For any predetermined finite nonempty family of supplied offsets the uniform probability lower bound implies a positive proportion of roots have a positive proportion of these offsets qualifying, by averaging indicators bounded by one. Privacy and the inherited translation-fiber bound then give the prior distinct-residual corollary. We do not assert a stronger four-index sign-oriented matching theorem under only this particular D_u-averaged input; that would require the analogous error bound for its own candidate rectangles.

## 2. Refined certified thresholds

All exponent parameters are exact multiples of 1/10000. The directed recurrence and upper rectangle integrals are inherited from the previous hybrid certificate; only the rows have changed.

| sufficient EH(theta) | A | a | b | c | certified weighted margin |
|---|---|---|---|---|---|
| .7063 | .7061 | .1360 | .7039 | .6801 | .000920262749684205 |
| .7063 | .7061 | .1380 | .7028 | .6806 | .000776617607993152 |
| .7084 | .7082 | .1500 | .6980 | .6831 | .000992402091547306 |
| .7167 | .7165 | .1700 | .6960 | .6933 | .001575916038845890 |

Here EH(theta) is sufficient by the same pointwise CRT transfer from HYBRID-P3, since A+rho<theta. The new average-only hypothesis above is independently sufficient for each row; it is not asserted equivalent to EH. The old .138/.15/.17 rows required .7065/.7085/.7170 respectively. All four margins were executed at scale 10^18, with 720000 recurrence mesh points and 400000 cells per exponent unit; source 7517698b15532d31468df39d45dcb82c4cc50718, exact receipt f2529a90d9cb255070d765fd2fc0ecfc5cd847a7. eta=.00001, B=.9999, and the original exponent bound log_X r<2.0001 are unchanged. The new thresholds are sufficient, not optimal.

This proves a conditional implication using the inherited analytic lemmas; the numerical receipt establishes only the strict scalar inequalities. Unconditional P3, pointwise genuine-prime existence and the unrestricted registered root remain OPEN. Do not file this auxiliary result as a registered proof.

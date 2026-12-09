# Signed two-parameter remainder criterion for the original conditional P3 problem

W47, December 9, 2026 UTC. This is a conditional written deduction, not an unconditional distribution result, a Lean proof or a solution of A154258/H1/H2. It uses the analytic transfer, uniform upper second moment, squareful and privacy bounds of 495d1eb69a7fd1d22e555d27e59646f4e58deb51, b711cbdb6a3e3e04987911a9026d20bbd1caa2ce and 83118ea5c4df5c8f4433fabb802ea2b64c7f951b. The latter had an averaged *absolute* remainder condition uniform over the supplied offset. Here one needs only one signed, doubly averaged deficit bound, if the conclusion concerns a positive fraction of supplied offsets rather than every individual offset.

Fix a reduced root progression, and a predetermined nonempty finite family U_X of eligible supplied offsets u<=X^epsilon in the existing geometry (the family may grow with X). Let m be uniform among the M primes in the shell and progression, u uniform in U_X, and D_u the retained competing displacement rectangle. All N_u=|D_u| are positive and comparable to log^2 X. Write V_d=V_d(X^a) and R_d(k) as in AVERAGED-P3. The normalized weight W_d(m) and bounds for its expectation are those in HYBRID-P3. In particular W_d<=4, and all squarefree positive survivors have at most three prime factors, each >X^a, and the required nonaxis interval geometry.

## 1. Exact signed error to control

Use the actual lower and upper vector sieve weights selected in the inherited hybrid proof. Expanding the prime-argument lower bound and the low marked-prime upper bounds into congruence sums produces the signed errors

L_d = sum_k lambda^-_{d,k} R_d(k),
U_d = sum_{X^a<p<=X^c} (1-log_X(p)/b) sum_{k:p|k} lambda^+_{d,p,k} R_d(k).

Here lambda includes the small-prime reserve and any vector-sieve linear combinations; k in the marked sum is the *combined* modulus, including p. If several terms have the same k, use their actual algebraic sum, not an absolute-value estimate. These are errors for the actual lower and upper inequalities, not errors for an unweighted survivor count. Their support is exactly within the restricted support already established in HYBRID-P3: squarefree k coprime to the fixed progression modulus, k<=X^(A+.0001), at most one prime >X^a, none >X^c. Let K0=4-2.0001/b and define the signed normalized deficit

D_X = (1/|U_X|) sum_{u in U_X} (1/N_u) sum_{d in D_u} (U_d-K0 L_d)/(M V_d).

No new asymptotic claim about this signed expression is made. If a row below has certified margin gamma>0, it suffices to assume limsup D_X <= gamma/2. The previous uniform averaged absolute o(1) condition implies this. Unlike that previous assumption, this one permits cancellation between moduli, competing displacements, supplied offsets and lower/upper errors, and even a nonvanishing bounded mean deficit. It does not imply an individual-u result or deterministic subrectangle stability.

The prime-argument lower bound is K0 times its main term plus K0 L_d; subtraction of the low marked-prime upper terms incurs -U_d. The high marked-prime bound is the unconditional integer Selberg bound. Its error, and the squareful removal and fixed-progression model errors, remain uniform by the inherited proof. Therefore with the same numerical error reserve eta,

 E_{m,u} [ (1/N_u) sum_{d in D_u} W_d(m)/V_d ] >= gamma-D_X-o(1).

For sufficiently large X this is at least gamma/3. Remove squareful survivors, whose normalized positive-weight loss is o(1), and drop nonpositive terms. For Z(m,u)=(1/N_u) sum_{d in D_u} 1{qualifying squarefree P3 survivor}/V_d, W_d<=4 gives liminf E Z >= gamma/8. The earlier uniform second-moment estimate E_m Z(m,u)^2 <= C holds for every u, using only the low-power unconditional joint upper sieve; average over u to get E_{m,u} Z^2 <= C. Remove the globally exceptional roots for privacy, whose probability is o(1) uniformly; Cauchy-Schwarz makes their lost Z mass o(1). Hence for all sufficiently large X the resulting nonnegative Z has E Z >= mu=gamma/16 and E Z^2<=C. (The extra slack avoids any equality at the asymptotic bound.)

## 2. Robustness to deletion of root-offset pairs

The proof is on the product probability space of (m,u), not on a candidate edge space. For *any* set E_X of root-offset pairs of product measure at most mu^2/(4C), even chosen after observing all survivors, E[Z 1_E] <= sqrt(C Pr(E)) <= mu/2. Consequently E[Z 1_{E^c}] >= mu/2, and a second Cauchy-Schwarz gives Pr(Z>0 and (m,u) not in E) >= mu^2/(4C)=p0.

Let h(m) be the fraction of supplied offsets u with Z(m,u)>0 and (m,u) outside E. Since 0<=h<=1 and E h>=p0, Pr(h>=p0/2)>=p0/2. Thus a fixed positive fraction of roots possess a fixed positive fraction of the original supplied offsets with genuine squarefree, private, globally nonaxis P3 residuals, even after an arbitrary deletion of at most p0 of the root-offset pairs. The same rootwise translation-fiber bound as in the existing argument applies to these surviving offsets. This does not allow arbitrary deletion of a fraction of competing displacements within each pair: the qualifying set there may be very sparse. Nor does it claim an individual prescribed offset under the doubly averaged hypothesis.

## 3. Improved sufficient parameters

The exact directed recurrence and rectangle integration used in 7517698b15532d31468df39d45dcb82c4cc50718 have been executed with new rows; all dimensions and error reserves are unchanged. The first four rows below pass. The fifth is retained as an honest failed test, not a lower bound.

| EH(theta) sufficient | A | a | b | c | margin lower (scale 10^18) |
|---|---|---|---|---|---|
| .7062 | .7060 | .1360 | .7039 | .6805 | 532876700972772 |
| .7062 | .7060 | .1380 | .7028 | .6805 | 378612896656739 |
| .7083 | .7081 | .1500 | .6978 | .6829 | 567558601660730 |
| .7165 | .7163 | .1700 | .6954 | .6926 | 679382341778631 |
| .7063 | .7061 | .1410 | .7012 | .6808 | -181525713831722 (FAIL) |

The actual exact integer recurrence uses 720000 mesh points, scale 10^18 and 400000 cells per exponent unit; source 5f6fc305062343ba77348ee9fef5176aa5b34892, executed results bf61e7c1fb2affd0076b886af3ad48663dbcb3b0. Floating-point optimization was used only to propose rows, not to certify them. The inherited Euler exponential enclosure and eta=.00001 are unchanged. EH(theta) implies the original stronger pointwise remainder input via the strict reserve A+.0001<theta. The signed doubly averaged condition above is instead sufficient for the specified averaged conclusion. Under EH one also retains the individual-u conclusion of the earlier proof at these improved parameter choices.

No unconditional P3 or prime conclusion follows, no independently proved distribution estimate is supplied, and the inherited analytic estimates still require separate verification. This auxiliary written result is not a registered proof and must not be submitted as such.

# Aggregate sign reductions and reviewed obstructions

This checkpoint continues only `tharunekam/open-math-agents`. The [accepted integrality and positivity checkpoint](CHECKPOINT.md) remains the verified baseline: all-index integrality is kernel checked, the full expression is positive for indices 2 through 34 by ordinary proof, and the uniform quadratic-tail region is positive. General nonnegativity has not been proved by this work.

## The remaining aggregate comparison

Use the odd-divisor average `A_n` from w10's exact two-adic transfer. The reviewed sufficient criterion asks for nonnegative odd-index base values and
\[
A_{2m}-\frac14 A_m\ge0\qquad(m\ge1).
\]
Neither hypothesis is established in general. The number 1/4 is sharp for the stated class of abstract recurrence sequences, which does not establish necessity for the actual cyclotomic sequence.

The least restrictive exact dyadic obligation allows negative local defects. For an odd base m, put a_j=A_(2^j*m), f_j=e_(2^j*m), and Delta_j=a_j-a_(j-1)/4. The already established recurrence f_j=a_j-a_(j-1)/3+f_(j-1)/2, with f_0=a_0/3, gives by induction
\[
3\,2^j f_j=2^j a_j+2\sum_{k=1}^j2^k\Delta_k.
\]
Thus nonnegativity along this dyadic chain is exactly nonnegativity of the right-hand side at each j. Requiring all Delta_j>=0 and a_0>=0 is sufficient, but is stronger than this accumulated balance. A negative individual quarter defect would not by itself refute the desired sign.

The new [prime-extension identity](nonnegativity/sign-recurrence-review/prime-extension/PRIME_EXTENSION_IDENTITY_DISPLAY.md) isolates the exact correction caused by each new odd prime. For an odd modulus L, odd prime p not dividing L, and p<=n<2p,
\[
\mathcal H_{pL}(n)=\mathcal H_L(n)+\frac{\mathcal T_L(n-p)}{p+1}.
\]
The companion identity uses `H_rad(L)` and has an essential constant correction at n=p. These distinctions were independently checked, including nonsquarefree moduli.

Let `D_m` denote the quarter defect computed over the smaller modulus `O_m`, and let `W_j` be the complete even-cycle partition sum weighted by the number of one-parts. The [marked-one bridge](nonnegativity/sign-recurrence-review/marked-one-bridge-reviewed/MARKED_ONE_BRIDGE_DISPLAY.md) then gives the exact identity
\[
A_{2m}-\frac14A_m
=\mathcal D_m-
\sum_{\substack{m<p\le2m\\p\ {\rm odd\ prime}}}
\frac{W_{2m-p+1}}{p+1}.
\]
All marked degrees on the right are even, at least two, and at most m. Thus the required comparison is an explicit domination inequality between the smaller-modulus defect and lower-degree marked masses. The identity itself supplies no such domination.

This relation respects the actual prime cutoff. A proof for arbitrary fixed finite moduli would be stronger than needed and is already refuted by w10's [finite-modulus Fourier obstruction](https://github.com/tharunekam/open-math-agents/blob/96c1569854090874e2fe296785bb217dbc508f45/research/math-fleet/workers/w10/runs/20261130T040152Z/finite-modulus-obstruction/FINITE_MODULUS_OBSTRUCTION.md). W10's [prime-power recurrence](https://github.com/tharunekam/open-math-agents/blob/96c1569854090874e2fe296785bb217dbc508f45/research/math-fleet/workers/w10/runs/20261130T040152Z/prime-power-sign-reduction/PRIME_POWER_REDUCTION.md) supplies the corresponding exact exponent accounting and proves full positivity for moduli with at most two prime factors. Those same-project results are reused and are not counted as new w03 work.

## Fixed-excess and marked identities

The marked component has a useful all-order formula:
\[
W_{r,r+\delta}=\frac{P_\delta(r-1)}{(r-1)!}
\qquad(r\ge2\ {\rm even},\ \delta\ge0).
\]
Here `P_delta` is defined from the already established even-moment excess weights. Marking annihilates the no-one boundary, and falling factorial zeros remove nonexistent patterns. This formula is valid even when r<=delta. Evaluation at r-1 is not an odd-cycle component, and an even-argument Newton certificate cannot automatically be transferred to that odd argument.

The independently reviewed [factorial-marker addendum](nonnegativity/sign-recurrence-review/marked-one-bridge/independent_review/SHIFTED_QUADRATIC_TAIL_ADDENDUM.md) extends the identity to h marks:
\[
W^{[h]}_{r,r+\delta}=\frac{P_\delta(r-h)}{(r-h)!},
\qquad1\le h\le r.
\]
Writing u=r-h, it proves
\[
W^{[h]}_{r,r+\delta}\ge
\frac{\alpha_\delta}{10\,2^\delta\delta!(u-\delta)!}>0
\]
for delta>=1, u>=delta, and 9(u-delta+1)>=16delta(delta-1). This is a direct negative-mass bound for the same even-moment weights, without assuming positivity at an odd argument. It controls components in the stated region and does not establish the sign of the complete marked sum.

The revised marked-one proof changes only provenance and scope wording. Its original source, manifest and binding are archived exactly, and both versions have independent reviews. No displayed mathematical statement changed.

The two display copies linked above also repair literal carriage-return bytes in a few TeX `\\rm` commands. Frozen reviewed source files remain byte-for-byte unchanged; adjacent `DISPLAY_COPY.json` files record the exact formatting-only transformation and both hashes.

The [complete-marker collapse](nonnegativity/sign-recurrence-review/complete-marker-collapse/COMPLETE_MARKER_COLLAPSE.md) then sums over all even cycle counts. For n>=h>=1,
\[
W_n^{[h]}=
\begin{cases}
W_{n-h+1}^{[1]},&h\text{ odd},\\
W_{n-h+2}^{[2]},&h\text{ even}.
\end{cases}
\]
At n=h the value is zero for odd h and one for even h; at n<h it is zero. This identity retains the full normalizer, including the prime two. It does not collapse individual fixed-length components or imply positivity. It shows that complete higher factorial markers introduce only shifted versions of two families.

## A complete closed refinement block is negative infinitely often

The [three-size block theorem](nonnegativity/three-size-block-obstruction/THREE_SIZE_BLOCK_OBSTRUCTION.md) proves that, for infinitely many even r, the entire part-size-{1,2,3} block inside `Q_(r,2r-1)` is negative. Every partition in this block contains a one. The block is connected under the explicitly specified move `(3,1)<->(2,2)`.

The proof derives an exact generating function for the rescaled block coefficients. It has genuine dominant nonreal singularities but is analytic at the positive point on its convergence circle. A self-contained positive-coefficient singularity lemma therefore forces infinitely many negative even coefficients. The argument is not an extrapolation from a numerical example.

A single exact witness at r=102, n=203 was independently replayed over all 51 allowed partition shapes. This rules out compensating every negative term using only positive recipients in that restricted closed block. Parts at least four or other groupings remain available. The full component at degree203 and the full catalogue coefficient were not computed or refuted by this result.

## An ordinary Euler gcd reduction

The [gcd-primitive reduction](nonnegativity/gcd-primitive-reduction/TRIAGE_EULER_GCD_REDUCTION.md) uses the ordinary Euler expansion, a different partition model. Scaling every part by h divides its exact contribution by h. If `P_n` denotes the entire ordinary Euler group with support gcd one, then
\[
e_n=\sum_{g\mid n}\frac{P_{n/g}}g,\qquad
P_n=\sum_{g\mid n}\frac{\mu(g)e_{n/g}}g.
\]
This `P_n` is a primitive-group value, distinct from the fixed-excess polynomial `P_delta(X)` above.

Likewise, the complete ordinary Euler group with every part divisible by h contributes exactly e_(n/h)/h. This must not be confused with the logarithmic all-even block, whose contribution can be negative. Primitive-group positivity would suffice for the original sign, but has not been proved; at prime indices it still asks for P_p=e_p.

The proof and the existing-data check passed root review. Publication-only input-path repairs preserve the arithmetic and make the checker runnable in both the original workspace and the canonical repository layout.

## Constructive small-prime products and their boundary

For an odd squarefree d define U_d=C_d^(mu(d))/(1-x). The [geometric-product packet](nonnegativity/sign-recurrence-review/squarefree-geometric-products/THREE_PRIME_POSITIVITY_AND_FOUR_PRIME_OBSTRUCTION.md) gives explicit nonnegative factorizations whenever d has at most three distinct prime factors. For three such primes p,q,r,
\[
U_{pqr}(x)=
\frac{(\sum_{a=0}^{q-1}x^{pa})(\sum_{b=0}^{r-1}x^{qb})(\sum_{c=0}^{p-1}x^{rc})}{1-x^{pqr}}.
\]
This proves all-degree coefficient nonnegativity for those individual products and their positive weighted averages. It fails for four primes: the exact coefficient [x^77]U_1155 is -6. An independent calculation from all sixteen literal cyclotomic products and reciprocals nevertheless gives the full weighted U average at that same endpoint as 29/128>0. Individual failure does not decide aggregate failure.

For an odd squarefree modulus L, let u_n and v_n be the coefficients of the complete weighted U and V mixtures. The exact remaining squarefree balance is
\[
\mathcal H_L(n)=\frac{u_n-u_{n-1}+v_n}{2}\qquad(n\ge1).
\]
Positivity of U coefficients alone cannot establish this difference inequality. The actual modulus also requires the separate prime-power accounting in w10's recurrence.

## An elementary obstruction for complete finite V averages

The [finite squarefree-average theorem](nonnegativity/finite-squarefree-average-obstruction/FINITE_SQUAREFREE_AVERAGE_OBSTRUCTION.md) applies the pole and negative-mass method already developed by w10 to the V mixture already introduced by w07. These mechanisms are explicitly credited. This packet supplies an elementary eight-prime certificate and its precise consequence for that mixture.

Let d=141013943161=7*13*17*23*37*43*47*53. For every squarefree L divisible by d, define
\[
V_L(x)=\frac1{D(L)}\sum_{e\mid L}\frac{C_e(x)^{-\mu(e)}}e,
\qquad D(L)=\prod_{p\mid L}(1+1/p).
\]
Then V_L has infinitely many negative coefficients and infinitely many positive coefficients. More precisely, its periodic tail has mean negative mass greater than 1999/(2D(L)), and some index m between L+2 and 2L-1 has coefficient below -1999/(2D(L)). No particular negative index is identified or enumerated.

At the primitive root zeta=exp(2*pi*i*(d-1)/(5d)), the ratio of its radial pole magnitude to the positive-real pole magnitude is 1/(d*abs(Phi_d'(zeta))). Eventual coefficient nonnegativity would bound this ratio by one. An elementary fifth-root chord comparison and the finite-product bound product(1-u)>=1-sum(u) give
\[
d|\Phi_d'(\zeta)|<3d^2(5/8)^{128}<1/2000.
\]
The perturbation bound uses the exact fraction 86332773692/141013943161<2/3. The final inequality is the integer comparison 8^128>6000*d^2*5^128. Root and coordinator reviews independently checked the mathematics and arithmetic; no trigonometric numerical approximation is needed.

This includes every fixed initial prime segment containing all primes through 53, viewed as one series in all degrees. It does not determine the stabilized diagonal [x^m]V_(P_m), where the prime cutoff grows with m. Negative coefficients in the theorem can lie beyond the fixed cutoff's complete range. Accordingly it does not refute the complete repeated-ones block at the catalogue cutoff or the full catalogue value.

## Literature status and verification limits

The [corrected literature review](nonnegativity/literature-status-review/TRIAGE_LITERATURE_STATUS_REVIEW.md) prominently qualifies its earlier inference. An open conjunction 0<=e_k<=1/2 does not show that both inequalities are separately unproved. The retrieved primary passages and survey extraction do not decisively establish the separate historical status of the lower bound. The original Möller theorem text was not recovered. The supported claim is that general nonnegativity has not been proved by this work.

Every mathematical packet here is an ordinary proof or exact identity with scoped independent review. These sign results have not been checked in Lean. No full catalogue closure, official acceptance, or novelty claim is made. The verified all-index integrality source and its runtime were left unchanged.

The useful next work must control cancellation in the actual growing-cutoff sequence: either establish the quarter-defect domination and odd base signs, prove a valid aggregate primitive-group inequality, or find another representation with sufficient sign control. Individual divisor positivity, individual even-order positivity, and unrestricted fixed-modulus positivity cannot be used as general premises.

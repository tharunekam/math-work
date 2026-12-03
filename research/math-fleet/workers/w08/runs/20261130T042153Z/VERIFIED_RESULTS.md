# Verified results: exact catalog steps and Erdős396 research

**Verification baseline: 30 November 2026, completed helper runs 1–6.** In `tharunekam/open-math-agents`, the prior and current owned runs have delivered **eight accepted, merged exact catalog steps**. Separately, complete pinned compiler artifacts certify **19 selected Erdős396 declarations across 12 helper modules**, each with a named statement guard: **38 successful axiom reports**. These include the composed semiprime equivalence and the necessary bound of at least $2L$ distinct large prime divisors. The endpoint-existence problem remains open.

## Eight accepted catalog steps

Each source link below identifies the exact proof at its merge commit. “Accepted” refers to the repository's unmodified catalog checker and the recorded merge, with the precise scope shown.

1. **OEIS A349661, R1.H1:** every integer $1\le n\le200$ has natural-number witnesses satisfying $2x^4+2y^2+z^2+4^w=2n$. The range above 200 remains open. [Proof][c1] · [check][ci1] · [artifact][ca1].

2. **OEIS A108068, R1.H1:** the ordered factorial-product representation count attains six at $n=720$. This proves attainment; the universal upper bound of six is still required for the parent maximum claim. [Proof][c2] · [check][ci2] · [artifact][ca2].

3. **Erdős853(i), R1.H1:** if every positive even integer occurs as a consecutive-prime gap, then the least positive even gap missing from the observed prefix tends to infinity. The occurrence premise and unconditional parent remain unresolved. [Proof][c3] · [check][ci3] · [artifact][ca3].

4. **Erdős850, R1.H1:** a certificate with $x\ge2$, $d\ge1$ and $x(x+1)(x+2)(x+d)(x+d+1)(x+d+2)\mid d^k$ yields distinct triples whose corresponding entries have equal prime-factor sets. Existence of that certificate remains the open H2. [Proof][c4] · [check][ci4] · [artifact][ca4].

5. **Vizing's conjecture, R2.H1:** the domination-number inequality holds for finite Cartesian-product graphs when either factor is edgeless, including empty vertex types. The general conjecture remains open. [Proof][c5] · [check][ci5] · [artifact][ca5].

6. **OEIS A279931, R1.H1:** for each $1\le n\le500$, there is a prime strictly between $n^2$ and $(n+1)^2$. The unbounded Legendre conjecture remains open. [Proof][c6] · [check][ci6] · [artifact][ca6].

7. **Stable set meeting longest directed paths, R2.H1:** a finite acyclic digraph has a stable vertex set meeting every longest directed path. This completes the exact acyclic leaf; the cyclic case remains open. [Proof][c7] · [check][ci7] · [artifact][ca7].

8. **OEIS A343384, R1.H1:** every $0\le n\le1000$ has positive natural $a,b,c,d$ with $\lfloor a^3/3\rfloor+\lfloor b^3/4\rfloor+\lfloor c^3/5\rfloor+\lfloor d^6/6\rfloor=n$. The tail above 1000 remains open. [Proof][c8] · [check][ci8] · [artifact][ca8].

These are completed formal obligations in this repository. The finite certificates and known special cases carry no claim of a new numerical record or of solving their broader parent conjectures.

## Nineteen checked Erdős396 helper declarations

Write $C(N)=\binom{2N}{N}$, $W_L(N)=\prod_{j=0}^{L-1}(N-j)$, and $v_p$ for prime valuation. A prime is “paid” when its valuation in $C(N)$ covers its valuation in $W_L(N)$.

**Governor transfer — five declarations.** A governor is a positive integer $m$ satisfying $m\mid C(m)$. The checked module proves: valuation monotonicity from $m$ to $m+j$ when $p\mid m$ and $j<p$; payment transfer from a governor; the unique residue of a window term divisible by $p\ge L$; for $N\ge L$, payment of all primes $p\ge L$ by a whole window of governors; and finally $W_L(N)\mid C(N)$ if the primes $p<L$ are also paid. Existence of such a window is a separate requirement. [Exact source][h1], [run 1][run1], [artifact][artifact1].

**Compact counterexample — four declarations.** At $N=9,541,773,125$, the compiler checks $v_{17}(C(N))=0$, $17^4\mid N-1$, $17^4\mid W_3(N)$, and consequently $W_3(N)\nmid C(N)$. These four declarations certify one concrete obstruction; additional ordinary numerical properties of this example are not included in the formal count. [Exact source][h2], [run 1][run1], [artifact][artifact1].

**Aligned local threshold example — one declaration.** For

$$
N_0=134331613814595916924579668740094717436029261599999,
\qquad M_0=2743489034562276000,
$$

the checked conjunction is $M_0\mid N_0+1$, $v_{23}(W_{19}(N_0))=v_{23}(C(N_0))=19$, and $2N_0<23^{38}$. This certifies alignment and payment at the single prime 23; full-window divisibility is not asserted. [Exact source][h3], [run 1][run1], [artifact][artifact1].

**Exact alignment obstruction — one declaration.** For $L\ge3$, under the reduced-factorial alignment hypotheses in the source, the normalized factors $r_c=(N+1)/c-1$ have no prime divisor at most $L$, satisfy $r_c\equiv-1\pmod3$, are coprime to $c$, and are pairwise coprime. Every window term is nonsquare. Consequently all translated quartic candidates $N=4x^4+j$, $j<L$, are excluded under those hypotheses. [Repaired exact source][h4], [run 2][run2], [artifact][artifact2].

**Balanced semiprime window criterion — one declaration.** Suppose $N\ge L\ge1$, all primes at most $L$ are paid, and for every $1\le c\le L$ there are primes $L<p_c<q_c$ with

$$
N+1-c=cp_cq_c,\qquad
(2c-1)(q_c-p_c)<p_c<2c(q_c-p_c).
$$

Then $W_L(N)\mid C(N)$. This is a complete conditional divisibility theorem; the simultaneous factorizations remain hypotheses. [Exact source][h5], [run 2][run2], [artifact][artifact2].

**Four further statements are now checked**, one declaration each, in [run 3][run3] and its [complete artifact][artifact3], using the [immutable third-batch sources][batch3-source]:

- **Arbitrary-height local family:** for every bound $B$, there are $N,e\ge B$, both at least 19, with $M_0\mid N+1$, $v_{23}(W_{19}(N))=v_{23}(C(N))=e$, and $2N<23^{2e}$. This is an infinite family of aligned, locally paid examples; it does not assert full-window divisibility. [Exact source][h6].
- **Necessary ratio boundary:** for $c\ge1$ and primes $c<p<q$, the inequality $q\ge2cp$ forces $v_q(C(cpq+c-1))=0$. [Exact source][h7].
- **Exact semiprime valuations:** for $c\ge1$ and primes $4c^2<p<q<2cp$, putting $N=cpq+c-1$ gives $v_p(C(N))=\lfloor2(cq\bmod p)/p\rfloor$ and $v_q(C(N))=\lfloor2(cp\bmod q)/q\rfloor$. Both valuations are positive exactly when the two doubled remainders reach their respective primes. [Exact source][h8].
- **Alignment forces large components:** for $L\ge19$, if every prime at most $L$ has a power greater than $L$ dividing $N+1$, then eight distinct such prime powers give $L^8<N+1$. With $N+1=c(pq+1)$, $1\le c\le L$ and $q<2cp$, this yields $pq\ge L^7$ and $p>4L^2$. This arithmetic implication does not require primality of $p,q$. [Exact source][h9].

**Aligned semiprime equivalence — one declaration.** Under the exact alignment hypotheses, $N\ge L\ge19$, full small-prime payment, and simultaneous factorizations $N+1-c=cp_cq_c$ with primes $L<p_c<q_c$, full-window divisibility holds exactly when every $c=1,\ldots,L$ satisfies

$$
q_c<2cp_c,\qquad 2(cq_c\bmod p_c)\ge p_c,\qquad
2(cp_c\bmod q_c)\ge q_c.
$$

This is an equivalence within the stated factorization hypotheses, not an existence theorem. [Exact source][h10], [run 4][run4], [artifact][artifact4].

**Prime-power exclusion and distinct-prime count — two declarations.** For $N\ge L\ge19$, if every prime at most $L$ has a power greater than $L$ dividing $N+1$, a normalized term $N+1-c=cp^e$ with $1\le c\le L$ and prime $p>L$ prevents full-window divisibility. Combining this obstruction with the exact reduced-factorial alignment proves that every fully paid aligned window has **at least $2L$ distinct prime divisors greater than $L$**. The counting theorem assumes no semiprime factorization. [Exclusion source][h11], [count source][h12], [run 6][run6], [artifact][artifact6].

Every listed success was individually verified from complete artifacts: zero compiler exit, exact source/guard assembly, matching runtime before and after, and transitive axiom reports contained in `propext`, `Classical.choice`, `Quot.sound`. The runtime was Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Aggregate failures in runs 1, 2 and 4 leave their individually clean results valid; [run 5][run5] contributed no success, and its [negative artifact][artifact5] is preserved. The two final repairs succeeded in run 6. Failed versions and copied dependencies add nothing to the count.

## Reviewed ordinary quantitative results

These derivations and exact integer calculations have independent mathematical reviews. They are separate from the 19 kernel-checked statements.

**A sharper small-prime budget.** Let $B_L(X)$ count endpoints up to $X$ failing window payment at some prime below $L$, and let $G_L(X)$ count endpoints of length-$L$ governor runs. Joint carry/valuation counting proves $B_L(X)=\Theta_L(X^{\sigma_L})$ for this unrestricted failure set and a successful-window lower bound $G_L(X)-B_L(X)$. At width 19,

$$
\sigma_{19}=\log_{17}(4+\sqrt{33})=0.8035785434\ldots<0.804,
$$

improving the earlier sufficient growth exponent of about $0.9491$. Thus $G_{19}(X)/X^{\sigma_{19}}\to\infty$ along unbounded heights would suffice. No such governor-run lower bound is proved. [Derivation and scope][ordinary1].

**Exact finite-height local counts.** An incoming-carry digit recurrence computes the exact failure count separately for every fixed prime below $L$. Summing across primes remains a union upper bound $U_L(X)$, not an exact union count. At $L=19$, $X=10^{48}$, the bound is exactly $11841705474448313555548545545342515171661$, about $1.18417\cdot10^{-8}$ of the endpoint interval. All 28 prime/height records and four union budgets have an independent integer audit. This strengthens the finite criterion $G_L(X)>U_L(X)$ without establishing that any governor-run count meets it. [Exact count formula and evidence][ordinary2].

**Sharpness after all shifted small-prime tests.** Even restricting to endpoints where every shifted factor passes its own governor test at every prime below 19 leaves $\Theta(X^{\sigma_{19}})$ failures of whole-window payment at 17. The unrestricted exact-local union budget also satisfies $U_{19}(X)\sim B_{19}(X)$. The universal proof uses a fixed family and removes lower-order exceptional sets; its small numerical example is only illustrative. The family does not establish governor conditions at primes at least 19 and is incompatible with the actual R4 alignment. It proves a limitation of this filtering method, not an obstruction to the aligned search. [Proof and exact scope][ordinary3].

**Extension to every fixed finite prime filter.** A carry-preserving injection puts the equality-payment family in any fixed arithmetic progression with modulus coprime to 17, retaining order $X^{\sigma_{19}}$. Consequently, for **any fixed finite prime set $S$**, there are $\Theta_S(X^{\sigma_{19}})$ endpoints where every shifted factor passes its own local governor tests at $S\cup\{17\}$, the full window is paid at $S\setminus\{17\}$, and full-window payment fails at 17. The constants depend on $S$. This extends the filtering obstruction to selected primes above 19 while leaving primes outside the fixed set uncontrolled; no growing-set, all-prime governor, or R4-alignment conclusion follows. [Universal proof and fixed-parameter scope][ordinary4].

**Every fixed width, including the binary case.** For every fixed $L\ge3$ and finite prime set $S$, endpoints passing all shifted individual $S$-tests while failing whole-window payment at **some prime $p<L$** number $\Theta_{L,S}(X^{\sigma_L})$. Here $\sigma_L=\max_{p<L}\sigma_p$ over primes, with $\sigma_2=\log_2((1+\sqrt5)/2)$ and $\sigma_p=\log_p((h+\sqrt{h^2+4p})/2)$ for odd $p=2h+1$. A stronger fixed-$p$ family also pays the full window at $S\setminus\{p\}$. The binary congruence injection matches an increase in carry count with the same increase in exact valuation, covering $L=3$. This concerns the small-prime failure budget; it supplies no growing-cutoff, all-prime governor or R4-endpoint conclusion. [General theorem and proof][ordinary5].

**An explicit growing cutoff.** Quantifying the injection's digit cost by $B\le M^2$ extends the argument to

$$
Y(X)=\max\left\{2,\left\lfloor\frac{\log\log X}{4\log16}\right\rfloor\right\},
$$

where logarithms are natural. For fixed $L\ge3$, let $R_L(X)$ count endpoints passing all shifted individual tests at primes $r\le Y(X)$ but failing window payment at some prime below $L$. For positive constants $K_L,A_L$, eventually

$$
K_LX^{\sigma_L}e^{-A_L\sqrt{\log X}}\le R_L(X)=O_L(X^{\sigma_L}).
$$

Hence $\log R_L(X)/\log X\to\sigma_L$: the count is $X^{\sigma_L+o(1)}$. The same logarithmic exponent holds with each endpoint's own cutoff $Y(n)$. This gives a growing-filter lower bound with an explicit loss, rather than a uniform positive $\Theta$-constant; primes above the cutoff and the all-prime/R4 existence problem remain uncontrolled. [Uniform modulus estimate and growing-cutoff theorem][ordinary6].

**Final linear-modulus refinement.** Subset sums of $M-1$ units cover every residue modulo $M$. This gives digit penalties $B=M$ for odd chosen primes and $B=3(M-1)$ for the binary case, hence $B\le3M$. The improved cutoff is

$$
\widetilde Y(X)=\max\left\{2,\left\lfloor\frac{\log\log X}{2\log16}\right\rfloor\right\}.
$$

The earlier denominator-$4\log16$ result remains valid and unchanged. For a prime $p<L$ attaining $\sigma_L$, the improved lower bound has loss $\exp(-3C_L\log(\lambda_p)\sqrt{\log X})$, where $C_L$ is a fixed forcing constant depending on $L$ and $\lambda_p=p^{\sigma_L}$. Thus the residual small-prime failure count retains logarithmic exponent $\sigma_L$ at this larger cutoff, also with $\widetilde Y(n)$. Neither a uniform positive $\Theta$-constant nor an all-prime governor/R4 endpoint is asserted. [Subset-sum proof and final cutoff refinement][ordinary7].

## The remaining common-u existence problem

The relevant [deep R4 reduction][r4] is an inductive extension: for $k\ge17$, a paid endpoint of width $k+1$ must lead to one of width $L=k+2$. Its admissible modulus has the form

$$
M=M_{L,s}=\frac{L!}{2^{s-1}}
\prod_{\substack{L/2<p\le L\\p\ \mathrm{prime}}}p.
$$

The full R4 admissibility assumptions supply small-prime payment. A sufficient missing construction for the checked balanced-semiprime route is **one common positive integer $u$**, with $N=Mu-1\ge L$, such that for **every** $c=1,\ldots,L$,

$$
\frac Mc\,u-1=p_cq_c,\qquad L<p_c<q_c\text{ prime},\qquad
1+\frac1{2c}<\frac{q_c}{p_c}<1+\frac1{2c-1}.
$$

All linear values must use the same $u$. This packet supplies no such common witness even for width 19, and no theorem producing them for the widths required by R4. Individual residue feasibility, finite-prime payment and the local carry formulas do not establish this joint existence statement. The new exact local tests permit wider ratio choices, but preserve that simultaneous requirement. The semiprime restriction is a sufficient strategy, not a proved characterization of every possible R4 endpoint.

The two constructive routes still need quantitative input: either simultaneous factorizations at one common $u$, or enough full governor runs to exceed the proved small-prime failure budget. No such input or unconditional Erdős396 endpoint-existence theorem is supplied here.

[c1]: https://github.com/tharunekam/open-math-agents/blob/fe4f2e2e7108e01e6108e8ac194060421e27b663/proofs/oeis-a349661.R1.H1.lean
[ci1]: https://github.com/tharunekam/open-math-agents/actions/runs/46347741858
[ca1]: https://github.com/tharunekam/open-math-agents/actions/runs/46347741858/artifacts/15344259793
[c2]: https://github.com/tharunekam/open-math-agents/blob/5423aebc6b1bd7f48c02bf689f5229deb2aee08b/proofs/oeis-a108068.R1.H1.lean
[ci2]: https://github.com/tharunekam/open-math-agents/actions/runs/46348475769
[ca2]: https://github.com/tharunekam/open-math-agents/actions/runs/46348475769/artifacts/15345406872
[c3]: https://github.com/tharunekam/open-math-agents/blob/099722dca5e971ba29f07a895f7290f7c256ce93/proofs/Erdos853.erdos_853.parts.i.R1.H1.lean
[ci3]: https://github.com/tharunekam/open-math-agents/actions/runs/46349447897
[ca3]: https://github.com/tharunekam/open-math-agents/actions/runs/46349447897/artifacts/15345389333
[c4]: https://github.com/tharunekam/open-math-agents/blob/334b5ffc6a5a4717a64c787588933a9cb99d65bd/proofs/Erdos850.erdos_850.R1.H1.lean
[ci4]: https://github.com/tharunekam/open-math-agents/actions/runs/46353327771
[ca4]: https://github.com/tharunekam/open-math-agents/actions/runs/46353327771/artifacts/15346809819
[c5]: https://github.com/tharunekam/open-math-agents/blob/83d0efa3378f257e3661bac0f1294fbb21569c6c/proofs/VizingConjecture.vizing_conjecture.R2.H1.lean
[ci5]: https://github.com/tharunekam/open-math-agents/actions/runs/46354865027
[ca5]: https://github.com/tharunekam/open-math-agents/actions/runs/46354865027/artifacts/15347937271
[c6]: https://github.com/tharunekam/open-math-agents/blob/db230c690cf156e619ea19c172a35d978480b80e/proofs/oeis-a279931.R1.H1.lean
[ci6]: https://github.com/tharunekam/open-math-agents/actions/runs/46355608550
[ca6]: https://github.com/tharunekam/open-math-agents/actions/runs/46355608550/artifacts/15348586618
[c7]: https://github.com/tharunekam/open-math-agents/blob/127ba4d24a4e46b35eb664a7ee10a3d6579cf554/proofs/opg-stable-set-meeting-all-longest-directed-paths.R2.H1.lean
[ci7]: https://github.com/tharunekam/open-math-agents/actions/runs/46356929652
[ca7]: https://github.com/tharunekam/open-math-agents/actions/runs/46356929652/artifacts/15348613744
[c8]: https://github.com/tharunekam/open-math-agents/blob/bd52a2fbaba43da1b990159816cfa1637ca36f15/proofs/oeis-a343384.R1.H1.lean
[ci8]: https://github.com/tharunekam/open-math-agents/actions/runs/46357675714
[ca8]: https://github.com/tharunekam/open-math-agents/actions/runs/46357675714/artifacts/15349655285
[h1]: https://github.com/tharunekam/open-math-agents/blob/2c56b8d555b7c060d331d0a9ee49091bcfaf534b/research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/governor-transfer/GovernorTransfer.lean
[h2]: https://github.com/tharunekam/open-math-agents/blob/6e7d13feec13421e578c472d56b6feff87869bf9/research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/compact-counterexample/CompactCounterexample.lean
[h3]: https://github.com/tharunekam/open-math-agents/blob/6dc32fa161aebb36a63516d5cfc67edc4019b15f/research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/aligned-batch/AlignedLocalThreshold.lean
[h4]: https://github.com/tharunekam/open-math-agents/blob/c5eb653ac334bded6f9404470ce69dafd111f849/research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/batch2/MersenneAlignedWindowObstruction.v3.lean
[h5]: https://github.com/tharunekam/open-math-agents/blob/c5eb653ac334bded6f9404470ce69dafd111f849/research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/batch2/BalancedSemiprimeWindow.v1.lean
[h6]: https://github.com/tharunekam/open-math-agents/blob/377b3cf31d31fa40a85f1ca50aefee09a0165582/research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/batch3/AlignedLocalThresholdFamily.v3.lean
[h7]: https://github.com/tharunekam/open-math-agents/blob/377b3cf31d31fa40a85f1ca50aefee09a0165582/research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/batch3/SemiprimeRatioBoundary.lean
[h8]: https://github.com/tharunekam/open-math-agents/blob/377b3cf31d31fa40a85f1ca50aefee09a0165582/research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/batch3/SemiprimeExactValuation.v1.lean
[h9]: https://github.com/tharunekam/open-math-agents/blob/377b3cf31d31fa40a85f1ca50aefee09a0165582/research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/batch3/AlignedSemiprimeHeight.lean
[h10]: https://github.com/tharunekam/open-math-agents/blob/60fac77eff7dc8305df010e325916f1fdfb82a09/research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/batch4/AlignedSemiprimeCriterion.v1.lean
[h11]: https://github.com/tharunekam/open-math-agents/blob/e16e2cd048c982484b69e447a5ffc81beffb38c9/research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/batch6/AlignedPrimePowerExclusion.v3.lean
[h12]: https://github.com/tharunekam/open-math-agents/blob/e16e2cd048c982484b69e447a5ffc81beffb38c9/research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/batch6/AlignedLargePrimeCount.v2.lean
[run1]: https://github.com/tharunekam/open-math-agents/actions/runs/46361746833
[artifact1]: https://github.com/tharunekam/open-math-agents/actions/runs/46361746833/artifacts/15351310342
[run2]: https://github.com/tharunekam/open-math-agents/actions/runs/46363480058
[artifact2]: https://github.com/tharunekam/open-math-agents/actions/runs/46363480058/artifacts/15351730576
[run3]: https://github.com/tharunekam/open-math-agents/actions/runs/46364736230
[artifact3]: https://github.com/tharunekam/open-math-agents/actions/runs/46364736230/artifacts/15352172824
[run4]: https://github.com/tharunekam/open-math-agents/actions/runs/46366949106
[artifact4]: https://github.com/tharunekam/open-math-agents/actions/runs/46366949106/artifacts/15352683449
[run5]: https://github.com/tharunekam/open-math-agents/actions/runs/46368445756
[artifact5]: https://github.com/tharunekam/open-math-agents/actions/runs/46368445756/artifacts/15353402689
[run6]: https://github.com/tharunekam/open-math-agents/actions/runs/46370962993
[artifact6]: https://github.com/tharunekam/open-math-agents/actions/runs/46370962993/artifacts/15354143447
[r4]: https://github.com/tharunekam/open-math-agents/blob/3b6b263ff8e2e361638a5e5ba920cb7989d174dc/reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean
[batch3-source]: https://github.com/tharunekam/open-math-agents/tree/377b3cf31d31fa40a85f1ca50aefee09a0165582/research/math-fleet/workers/w08/runs/20261130T042153Z/helper-checks/batch3
[ordinary1]: https://github.com/tharunekam/open-math-agents/blob/e16e2cd048c982484b69e447a5ffc81beffb38c9/research/math-fleet/workers/w08/runs/20261130T042153Z/ordinary-research/JOINT_CARRY_VALUATION_BOUND.md
[ordinary2]: ordinary-research/EXACT_SMALL_PRIME_WINDOW_COUNT.md
[ordinary3]: ordinary-research/SMALL_PRIME_LOCAL_GOVERNOR_SHARPNESS.md
[ordinary4]: ordinary-research/FIXED_FINITE_PRIME_FILTER_SHARPNESS.md
[ordinary5]: ordinary-research/GENERAL_FINITE_PRIME_FILTER_SHARPNESS.md
[ordinary6]: ordinary-research/GROWING_PRIME_FILTER_LOWER_BOUND.md
[ordinary7]: ordinary-research/LINEAR_MODULUS_PRIME_FILTER_LOWER_BOUND.md

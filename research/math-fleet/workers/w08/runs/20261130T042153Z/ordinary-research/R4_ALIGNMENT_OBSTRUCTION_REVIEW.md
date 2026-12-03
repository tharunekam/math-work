# Independent review of the R4 alignment obstruction

**Pass: the universal ordinary mathematical argument is sound. No Lean compilation of this note is claimed.**

The reviewed note is SHA256 `b760a2d45ecd18586f6d87b81f6ff64c0d891cc2c0b5fe575aa7d0959fd8f291`. Its exact source is the deep reduction `reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean`, blob `dc5d6dd8b3463f8d5600dea352d6ee35bd440c63`, at `3b6b263ff8e2e361638a5e5ba920cb7989d174dc`. This is the Mersenne-reduced factorial route, with width `L=k+2≥19`; it is distinct from the root-level reduction also named R4.

The binary-depth hypothesis and the odd-prime factorial multiplicities imply that `Q_L=primorial(L)·lcm(1,…,L)` divides the exact modulus. Consequently each normalized factor `r_c=(N+1)/c−1` is positive, congruent to −1 modulo every prime at most L, and has no such prime divisor. The factors are pairwise coprime, and the window product is `L!·∏r_c`.

For `L≥3`, each `r_c` is 2 modulo 3. It therefore has a prime greater than L, congruent to 2 modulo 3, occurring to an odd exponent. Such a prime cannot divide c. This rules out every square or L-smooth multiple of a square in the window. Thus every translation of the counterfamily retaining its central term `4x⁴` is incompatible with the exact alignment. Alignment itself remains possible; other families remain open.

The stronger prime-count conclusion has an additional payment assumption. For `L≥5`, the prescribed powers of 2, 3 and 5 imply `N+1>L³` and `r_c≥L²`. If `r_c=p^e`, its residue modulo 3 forces e odd. At e=1, height forces p>2L and both digits of `N=cp+c−1` double with no carry. At e≥3, the checked boundary identity gives `V_p(N)=V_p(c−1)+V_p(c)≤2<e`. Either contradicts full-window divisibility. Hence each `r_c` has at least two distinct large prime factors, and pairwise coprimality yields at least `2L` distinct primes greater than L—38 at width 19. This is a necessary structure, not a contradiction or an existence theorem.

The review retains the restriction `p>2(L−1)` in the prior prime-power size obstruction. A concrete local check illustrates why: at `L=5,N=984,p=7,j=4,e=2`, the p-valuation of both the window and central binomial coefficient is 2, while `p^(2e)=2401>1968=2N`. This example is only local payment; it is not a fully divisible or R4-aligned endpoint.

## Independent arithmetic corroboration

- 488 admissible deep R4 moduli at widths 19 through 100 satisfy `Q_L | M`.
- 114 aligned windows give 2,451 normalized factors, 22,719 small-prime residue checks and 31,977 pairwise gcd checks.
- 156 small normalized factors were completely factored to check the odd-exponent residue claim.
- 6,768 prime-power boundary cases agree between Legendre valuations and direct digit carries; 564 relevant prime cases have zero carries.

All assertions pass. These finite checks support the reviewed derivation; they do not replace its universal proof. The detailed JSON records source identities, exact hypotheses, the audit artifact and explicit limitations. No blocking objections remain.

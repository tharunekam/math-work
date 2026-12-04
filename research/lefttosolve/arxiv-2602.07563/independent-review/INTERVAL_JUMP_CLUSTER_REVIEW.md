# Independent review of the interval-jump cluster proof

Reviewed on 2026-12-04 against the immutable source blob b72de1774a7283a02d337137754112b9121e8161 and the primary cluster theorem. The conclusion is the explicit fixed-radius theorem in [INTERVAL_JUMP_CLUSTER_EXPANSION.md](../INTERVAL_JUMP_CLUSTER_EXPANSION.md), including the stated all-order factorial cumulant bound. It is an ordinary mathematical result; no Lean or official checker verdict is attached.

## Finite identity

Conditioning on all horizon lengths makes the particles' remaining lifetimes independent. The transform for one particle satisfies the displayed first-lifetime recursion. Its successive substitution gives precisely one interval choice per birthplace, with activity (K_j-K_{j-1})/K_i. Averaging a configuration over the independent exponential horizons gives the finite rational factor for its covering count. The root replay in [INTERVAL_JUMP_CLUSTER_REPLAY.json](../INTERVAL_JUMP_CLUSTER_REPLAY.json) checks this identity against the backward physical holding process, independently of any cluster estimate: 54 boards, 324 exact Gaussian-rational comparisons and 62,712 configurations.

## Applicable theorem and constants

Theorem 1 and the fixed-root estimate (4) in [Ueltschi's primary paper](https://arxiv.org/pdf/math-ph/0304003) allow a finite complex activity measure, symmetric interactions whose pair factors have modulus at most one, an exponential integrability condition, and the stated weighted interaction inequality. The proof uses that criterion with the truncated jump measure, rather than assuming a positive real partition function.

For q at most 1/4, the real part of each a_j is at least 3/4 and its modulus at most 5/4. Thus every jump/interval pair factor is contractive in modulus; hard exclusions at a birthplace also satisfy the condition. The activity telescoping bound is valid because the real stage prices decrease and end at zero.

The chosen radius gives lambda exp(B) at most both 1 and 2h/5. Consequently v is at most half of the smallest horizon rate. A jump sees weighted interaction at most vt. An interval sees at most 1 from its competing birthplace choices and at most (5/2)H from its covered jumps. These are exactly its assigned bound B. Exponential integrability holds for every positive cutoff.

## Removing the infinite intensity and fixing the logarithm

The only connected clusters containing no interval are singleton jumps. Their removal subtracts exactly the divergent Poisson normalization. Every remaining connected contribution has an interval at which it can be rooted, giving a total absolute bound k lambda exp(B), uniform in the lower jump cutoff. For each fixed complex argument, the absolute integration domains increase as the cutoff decreases, so this bound justifies the limit of the connected series. The finite interval identity independently identifies the limit of its exponential with the physical normalized transform.

This produces a finite logarithm at every point of the closed stated disk; it does not infer nonvanishing from a nonzero limit of nonzero functions alone. The logarithms of cutoff partition functions, after subtraction, vanish at the origin and have a common bound. Their locally uniform limits therefore select the unique analytic branch at zero. The logarithm of the reference product contributes at most k log(4/3). Cauchy's coefficient estimate on smaller circles tending to the stated radius then proves the factorial cumulant inequality.

For m=n=2k, W is less than 4, h=1, and H is at most 1. Substitution gives the rank-independent radius exp(-7/2)/30 claimed in the manuscript. No passage to an asymptotic board is needed.

## Scope

The argument does not certify the conjectured unit disk. Its artificial single-particle reference poles are outside the proven small disk but can lie in the larger target disk. The original target remains in progress. The new result and the exact finite identity are saved as research prerequisites, without official_checked or publisher-ready metadata.

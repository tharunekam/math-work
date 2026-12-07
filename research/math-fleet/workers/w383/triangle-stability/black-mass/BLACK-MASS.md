# A power lower bound for the black spacetime population

Let $x(t,z)$ be any Rule 30 spacetime on nonnegative times and all integer sites. A closed spacetime square of radius $R$ uses the inequalities $|u-t|\le R$ and $|w-z|\le R$. Write $R_n=3^n-1$. If $t\ge R_n$ and $x(t,z)=1$, the square of radius $R_n$ centered at $(t,z)$ contains at least **$4^n$ distinct black sites**.

## Three consequences of the local rule

Fix an occupied center $(t,z)$ and an integer $1\le r\le t$.

* The time slice $t-r$ contains a black site between $z-r$ and $z+r$. If the slice were white there, its all-white forward light cone would make the center white.
* At least one cell of the two columns $z+r,z+r+1$ is black between times $t$ and $t+r$, inclusive. If the two columns were white throughout, the update at the nearer column would force column $z+r-1$ to be white from $t$ through $t+r-1$. A lone black left input has black output. Iterate this implication $r$ times.
* The two columns $z-r-1,z-r$ have the same property. A lone black right input also has black output. These arguments only use the three truth table values $000\mapsto0$, $100\mapsto1$ and $001\mapsto1$.

## Packing and the single seed

Take $r=2R+1$. Use the center plus one black site from each of the three preceding sets. The four centers are pairwise at sup-norm distance at least $r$. In particular, the past witness is at least $r$ time units earlier than both lateral witnesses, even when their spatial coordinates coincide. The left and right witnesses differ by at least $2r$ spatial units. Every witness is within $r+1$ of the original center. Their four entire radius-$R$ squares are therefore disjoint and fit in the radius-$(3R+2)$ parent. The original center belongs to only one child. The age condition for the three smaller squares follows from $t-r\ge R$. Induction from $R_0=0$, using $R_{n+1}=3R_n+2$, proves the claim.

For the genuine single black seed, time $R_n$ has a black extreme cell at $z=-R_n$. Its parent square uses only ages $0,\ldots,2R_n$. Every counted black site is inside the true seed cone since the exterior is white. If $N\ge1$ counts ages $0,\ldots,N-1$, choose the largest $n$ with $2\cdot3^n-1\le N$. Then $3^n>(N+1)/6$. The cumulative **black** count $C(N)$ therefore satisfies

$$
 C(N)\ \ge\ 4^n\ >\ \big((N+1)/6\big)^{\log_3 4}.
$$

There is also some row before $N$ with at least $C(N)/N$ black cells. The earlier left-edge clock estimate gives a logarithmic lower bound for every sufficiently late individual row. The single-seed triangle inequality of [lhallee/rule30-open](https://github.com/lhallee/rule30-open) gives a lower bound on **white** density. Positive density in the full triangle and the frequency of a prescribed stationary column each require additional arguments.

The accompanying finite program checks the three witness directions and their separation 348,870 times on 255 finite seeds. It constructs distinct leaves through depth five on the actual singleton. Run **node check_black_packing.mjs**. The general bound has a mathematical proof and independent review. The three core Lean files contain the all-scale distinct-site injection and genuine single-seed specialization. Their strict kernel gate is pending.

## Comparison with the previous conditional black-population estimate

The prior [row-run estimate](https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/negative-results/structure/black-density-from-row-runs.md) reads $C(N)\ge 2N^2/(M_N+3)$ and depends on the maximum horizontal black run $M_N$. The four-square packing requires no bound on $M_N$. Its hypotheses also hold for Rule 90. For the Rule 90 singleton the spatial row polynomial is $(X+X^{-1})^t$ over the two-element field, and its center coefficient vanishes for every positive $t$. At odd ages the exponent zero is impossible; at even positive ages the coefficient is the even central binomial coefficient. Thus these three local truth-table entries alone cannot imply positive stationary center frequency. No assertion of priority for the general geometric exponent is intended.

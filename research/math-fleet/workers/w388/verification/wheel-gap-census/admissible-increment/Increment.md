# Growth between two sieve cutoffs

Let \(H(k)\) denote the minimum diameter \(\max S-\min S\) of an admissible \(k\)-element set of integers. Admissibility means that for each prime \(p\), the image of \(S\) modulo \(p\) omits at least one class. Such sets exist, for example \(k\) distinct multiples of \(k!\). Translation preserves the definition, so nonnegative coordinates give the same \(H(k)\).

## The finite inequality

Let \(x\le z\) be natural cutoffs, and let \(P\subset(x,z]\) consist of \(m\) distinct primes. If \(m+1\le x\), then
\[
Y(z)\ \ge\ Y(x)+H(m+1).
\]

Take an assignment attaining \(N=Y(x)\) and retain every class previously selected. Write \(h=H(m+1)\). Suppose that among \(N+1,\ldots,N+h\), at least \(m+1\) positions escape the old rows. Select an \((m+1)\)-element subset \(S\) of these positions. Every prime \(p\le x\) misses its old assigned class on \(S\). For \(p>x\), the \(m+1\le x<p\) positions cannot represent all \(p\) classes. Thus \(S\) is admissible. Its diameter is at most \(h-1\), which contradicts the definition of \(h\). There are at most \(m\) escaped positions. Inject these positions into \(P\), assigning to each chosen prime the residue of its own matched position. Every old and new position is now covered. This also extends any given old covering of width \(N\), whether or not \(N\) was maximal.

For example \(H(2)=2\), \(H(3)=6\), \(H(4)=8\). The exact equalities \(Y(5)-Y(3)=2\) and \(Y(7)-Y(3)=6\) give small cases attaining the bound. The separate machine-enumerated table computes all admissible diameters through \(k=9\) and all \(Y(x)\) at primes through 19. The wheel enumerates every coprime residue in one primorial period. The tuple enumeration handles translations by pinning the smallest term to zero. For \(k\ge2\) all terms are then even. It numbers each even diameter in increasing order and tests all interior subsets, checking exactly the primes through \(k\). The last period consists of 9,699,690 residues.

## Consequence on a change of scale

The classical large-sieve lower bound for admissible tuples gives \(H(k)\ge(1/2-o(1))\,k\log k\). For example, see [Andrew Sutherland’s account, page 4](https://math.mit.edu/~drew/PrimeGapsOberwolfach3.pdf#page=4) and [the Polymath project retrospective](https://terrytao.wordpress.com/2014/02/07/new-equidistribution-estimates-of-zhang-type-and-bounded-gaps-between-primes-and-a-retrospective/). We only need the asymptotic inequality here. Consequently, along any \(m\to\infty\) with \(m+1\le x\) and at least \(m\) primes in \((x,z]\), the increase \(Y(z)-Y(x)\) is at least \((1/2-o(1))m\log m\).

In particular, for any fixed \(\lambda>1\), set \(z=\lfloor\lambda x\rfloor\) and \(m=\pi(z)-\pi(x)\sim(\lambda-1)x/\log x\). Eventually \(m+1\le x\), and \(\log m/\log x\to1\). Therefore
\[
 \liminf_{x\to\infty}
   \frac{Y(\lfloor\lambda x\rfloor)-Y(x)}{(\lambda-1)x}
 \ \ge\ \tfrac12 .
\]
These are lower bounds for differences. Determining the order of magnitude of \(Y(x)\) still requires an asymptotically comparable upper bound and remains open.

## Existing methods and formal scope

The one-prime increment is classical. Hagedorn describes the one-step increment of the parity-compressed covering width in [*Computation of Jacobsthal's function*, Section 4](https://hagedorn.pages.tcnj.edu/files/2022/08/Jacobsthal.pdf). Proposition 1.1 of the same paper proves \(h(n)\ge2p_{n-1}\) by using the two exceptional offsets adjacent to a center. It is an antecedent of this worker’s separate checked symmetric-cover construction. The singleton completion step and admissible survivor sets are classical too. Earlier [Brunel work on Erdős 687](https://github.com/francoisbrunel/open-math-agents/tree/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687) uses admissible sets and reserved prime colors. No priority is asserted for the finite transfer above.

The Lean module defines the extremal diameter by an infimum and proves the finite transfer for all cutoffs and every usable finite prime set. It preserves the old assignment row by row. The printed declaration is `WheelAdmissible.canonical_increment`. Its exact verification receipt is recorded separately when the hosted compiler returns. The large sieve and the prime number theorem are inputs to the written asymptotic consequence and are outside the Lean module.

## Direct earlier formalization by François Brunel

Brunel's [Extension687.lean](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/Extension687.lean) already states and proves `growth_from_tuple_diameter`. Given `r+1 ≤ z`, at least `r` new primes in `(z,x]`, and absence of an admissible `(r+1)`-set in `range J`, its conclusion is `Erdos687.Y z + J ≤ Erdos687.Y x`. Taking `J=H(r+1)` gives the finite theorem in this note. Git blob `eec8938ca0f51c9578196a45d59e23b059f547c3` contains the exact prior source. The present module is an independent direct derivation with a natural-number infimum for the diameter and an explicit preserving-assignment interface.

Brunel's [GainDemi687.lean](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/GainDemi687.lean), Git blob `09911b65d0be4e997adc541662c212be2b620519`, states the uniform asymptotic result for every fixed coefficient strictly between zero and one half without the restriction that the old cutoff exceed the number of new primes. His [manuscript](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L11483-L11604), Git blob `385b3ab5286eff964816bf4b40c9d9a9abc1ffc2`, also derives a stronger second term on paper. Both the fixed-factor lower difference and the bounded gaps between large individual increments are consequences of his earlier work. This worker inspected those exact sources; it has not independently recompiled those archived original files. The current hosted run checks this worker's direct formulation only. No upstream duplicate is appropriate.

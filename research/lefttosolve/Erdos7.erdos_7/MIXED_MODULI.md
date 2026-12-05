# At least 51 mixed moduli in an odd distinct covering system

Suppose that finitely many residue classes cover the integers and have distinct odd moduli greater than one. At least 51 of those moduli must have two or more distinct prime divisors. This necessary condition leaves open whether such a cover exists.

## Product space

Let the common period be the least common multiple of the moduli. The Chinese remainder theorem identifies residues modulo the period with prime-power coordinates. Write each coordinate in base $p$. For each $e$ up to the exponent of $p$ in the period, delete the $e$-th digit of the residue specified by the pure modulus $p^e$, counting the units digit first. If that modulus is absent, delete any digit. Choose the remaining digits independently and uniformly. Every point of this finite space avoids all pure classes. The mixed classes must cover the entire space.

A class with modulus $m$ prescribes the first $v_p(m)$ digits for each prime $p$ dividing $m$. Discard the class if any of those digits was deleted. Every remaining class has probability

$$
w(m)=1/B(m),\qquad B(m)=\prod_{p\mid m}(p-1)^{v_p(m)}.
$$

## Bounding the mass that a class adds

Use these fourteen anchor moduli in the order shown.

$$
15,21,33,39,51,57,69,87,93,35,55,65,85,95.
$$

For a subset $S$ of nonempty anchors, define $C(S)$ as the probability of missing their union after aligning all prescribed values in each digit coordinate to the same allowed digit. Inclusion–exclusion gives

$$
C(S)=\sum_{T\subseteq S}(-1)^{|T|}w(\operatorname{lcm}(T)),\qquad w(1)=1.
$$

The actual anchor union has probability at least $1-C(S)$. To prove this, fix every digit except one. A class unconstrained in the remaining digit either covers the entire fibre or misses it. If none of those classes covers the fibre, the other classes cover a set of distinct digit values. Aligning their values decreases or preserves the number covered. Applying this operation to each coordinate proves the inequality.

For a modulus $n$, let $S_n$ be the anchors in $S$ coprime to $n$. The event defined by $n$ is independent of the whole union of $S_n$ because it uses disjoint prime coordinates. Adding $n$ after all the classes in $S$ increases the covered probability by at most $w(n)C(S_n)$.

## The two ternary digits

For selected anchors $3p$ with distinct primes $p>3$, exactly two ternary units digits remain. Let $L$ and $R$ be the sets of primes requiring each of these digits. Within either row the $p$-digit conditions are independent. The probability covered by the selected anchors is exactly

$$
1-\frac12\left(\prod_{p\in L}\frac{p-2}{p-1}+\prod_{p\in R}\frac{p-2}{p-1}\right).
$$

Maximizing over all bipartitions gives an upper bound $H(S)$ for every subset consisting entirely of these anchors.

## Exact enumeration

For each subset $S$ of nonempty anchors, the calculation bounds its covered probability by $A(S)$. Start with $A(\varnothing)=0$. Minimize

$$
A(S\setminus\{a\})+w(a)C((S\setminus\{a\})_a)
$$

over $a\in S$. When $S$ consists entirely of the $3p$ anchors, also take the minimum with $H(S)$. Induction using the increment bound shows that every expression being minimized is an upper bound.

For at most $k$ nonempty mixed classes, add to $A(S)$ the largest $k-|S|$ scores $w(n)C(S_n)$ over mixed non-anchor moduli $n$. This bounds total covered probability for any set having exactly the nonempty anchors $S$. Every score is nonnegative, so the inequality also covers systems with fewer than $k$ nonempty mixed classes. Finally maximize over all $2^{14}$ choices of $S$.

For odd primes, $(p-1)^2\ge p$, so $m\le B(m)^2$. Enumerating odd $m\le192^2$ with $B(m)\le192$ includes every mixed modulus with weight at least $1/192$. Every omitted score is strictly smaller. For every anchor subset the script checks that the smallest score taken is at least $1/192$. All comparisons, products, and sums use exact rational arithmetic.

Run **python3 mixed_bound.py**. The bound for 50 classes is $1024016841539/1027320053760<1$, which excludes a cover. For 51 classes the bound is $5159270919259/5136600268800>1$. Both maxima occur with all fourteen anchors. The verification here is the exact Python calculation.

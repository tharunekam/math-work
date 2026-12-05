# Frequencies of large individual increases in the true maximal covering length

Write \(p_n\) for the increasing sequence of primes and \(\Delta_n=Y(p_{n+1})-Y(p_n)\). For every integer \(B\ge0\), there is an integer \(m\ge1\) such that **every** block of \(m\) consecutive prime additions past \(p_n\ge m+1\) contains an increase exceeding \(B\). The same conclusion holds for any increasing sequence of distinct prime cutoffs. This describes a frequency of increases in the prime index and leaves the order of \(Y(x)\) open.

## Two proofs

The admissible-diameter transfer already gives
\[
 \sum_{i=0}^{m-1}\Delta_{n+i}=Y(p_{n+m})-Y(p_n)\ge H(m+1).
\]
In particular \(H(m+1)>Bm\) implies the desired conclusion. The large-sieve lower estimate for \(H(k)\) permits \(m=\lceil\exp((2+\epsilon)B)\rceil\) for every fixed \(\epsilon>0\) and all sufficiently large \(B\). That analytic estimate remains a cited input in the written quantitative rate.

A second proof of the qualitative statement uses only elementary number theory and divergence of the prime reciprocal series. Fix \(Q>0\). For any finite admissible set \(S\), choose a missing class \(r_p\) modulo each prime \(p\mid Q\). The Chinese remainder theorem gives an integer shift \(t\equiv-r_p\pmod p\) for every such prime. The map \(s\mapsto(s+t)\bmod Q\) sends \(S\) to residue classes coprime to \(Q\). In any interval of \(Q\) consecutive integers this map is injective. Consequently such an interval contains at most \(\varphi(Q)\) points of an admissible set.

The ratios \(Q/\varphi(Q)\) are unbounded. Otherwise let a fixed \(B\) satisfy \(d\le B\varphi(d)\) for every positive integer \(d\). For any finite set \(F\) of primes, take \(Q=\prod_{p\in F}p\). The numbers \(Q/p\) are distinct divisors of \(Q\), so
\[
 Q\sum_{p\in F}\frac1p
 \le\sum_{d\mid Q}d
 \le B\sum_{d\mid Q}\varphi(d)=B Q .
\]
This would bound every finite prime reciprocal sum by \(B\). Their divergence is already formalized in Mathlib at `Nat.Primes.not_summable_one_div`. The finite identity \(\sum_{d\mid Q}\varphi(d)=Q\) is `Nat.sum_totient`.

Choose \(Q>B\varphi(Q)\) and \(m=\varphi(Q)>0\). Starting at \(x\ge m+1\), the \(Q\) consecutive integers immediately following an optimal old cover cannot contain \(m+1\) uncovered positions. Those positions would form an admissible set, contradicting the periodic injection. Assign a distinct new prime to each uncovered position. Thus any \(m\) new primes give total gain at least \(Q>Bm\), and at least one increment exceeds \(B\).

The main declaration in `PeriodicIncrements.lean` is `WheelAdmissible.syndetic_large_jumps`. The finite bound using \(H(k)\) instead has a separate telescoping proof in `BlockIncrements.lean`. The worker tracked the genuine canonical definition at FormalConjectures 9097e2f. Until their strict verification finishes these are staged Lean sources. The paper proof uses standard ingredients, and no priority assertion is made.

Brunel's previously formalized [GainDemi687.uniform](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/GainDemi687.lean) already implies the syndetic conclusion and its exponential bound by telescoping. His [Extension687.growth_from_tuple_diameter](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/Extension687.lean) gives the finite transfer used in the first proof. Our second proof takes an elementary CRT and totient route to the same qualitative conclusion. These are independent sources for existing consequences, with the original authorship explicitly attributed to François Brunel.

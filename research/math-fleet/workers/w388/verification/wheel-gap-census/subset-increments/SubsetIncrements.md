# A restriction on all orders of a tight sequence of increments

Let \(x\le z\), let \(k_1,\ldots,k_r\ge2\) with \(k_i\le x\), and set \(m_i=k_i-1\), \(h_i=H(k_i)\) and \(T=\sum_i h_i\). Suppose there are at least \(\sum_i m_i\) fresh primes in \((x,z]\). Write \(S\) for the set of all subset sums of \(h_1,\dots,h_r\), including zero. Then \(Y(z)\ge Y(x)+T\). If equality holds, the subset sums of the **enlarged list**
\[
                     h_1,\ldots,h_r,\quad Y(z)+1
\]
omit at least one residue modulo every prime \(p\le x\).

Write \(N=Y(x)\) and \(d=N+1\). Fix an old assignment covering \([1,N]\). In every interval of \(h_i\) consecutive sites at most \(m_i\) survive all old rows: any \(k_i\) such survivors form an admissible tuple in width \(h_i-1\), since \(k_i\le x\). This is Brunel's one-sided diameter argument. To get the baseline, concatenate \(r\) adjacent intervals of lengths \(h_i\) to the right of the old cover and allocate a distinct fresh prime to each survivor. The original rows do all of their work in every new segment. [Brunel, Extension687](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/Extension687.lean)

Now fix \(s\in S\) and put the chosen subset of intervals first. If the old rows already cover \(d+s\), insert that single site between the two parts. The remaining intervals still have the same survivor quotas wherever they are put. This yields width \(N+T+1\), contradicting equality. Reflecting the argument about the original interval shows that the same original rows miss \(-s\). To handle a negative physical coordinate, one can translate the entire finite interval and all its residue assignments by the same integer before normalizing its left edge. Thus \(-S\cup(d+S)\) misses a residue at every old prime. The identity \(T-S=S\) turns this union, translated by \(T\), into \(S\cup(Y(z)+1+S)\), the claimed enlarged subset-sum set.

## Consequences for the actual sequence

Modulo a prime, adjoining a nonzero element to a nonempty, nonfull subset-sum set increases its size by at least one: invariance under its nonzero translate would imply invariance under the entire cyclic group. Brunel formalized the same elementary modular fact as [CubesCongruences687.nonzero_directions](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/CubesCongruences687.lean) and used it for cubes common to many prime-owner rows. Applied to the enlarged list forced above, it shows that under equality at most \(p-2\) entries of the enlarged list can be nonzero mod \(p\). In particular,
\[
  \prod_{p\le\min(x,r+2)}p^{\,r+3-p}
           \ \mid\ (Y(z)+1)\prod_{i=1}^r h_i .
\]
One can omit \(Y(z)+1\) on the right if the exponents are reduced to \(r+2-p\), for \(p\le\min(x,r+1)\). If exactly \(p-2\) entries are nonzero, all nonzero entries agree up to sign modulo \(p\). Indeed two nonzero residues \(u,v\) with \(u\ne\pm v\) give four different sums \(0,u,v,u+v\). Each of the other \(p-4\) nonzero entries increases the size by at least one, filling the group.

Consequently two blocks with positive diameters both nonmultiples of three already give \(Y(z)\ge Y(x)+h_1+h_2+2\) for \(x\ge3\): the four prefix sums fill all of \(\mathbb F_3\). Every \(H(k)\), \(k\ge2\), is even, since the two endpoints of a minimizing admissible tuple have the same parity. Both genuine maximal widths are odd and the improvement over their even difference is therefore at least two. For repeated blocks of a fixed length \(h\), any \(p-1\) such blocks give a strict gain if \(p\le x\) and \(p\nmid h\). With \(p-2\) equal blocks, tightness forces \(p\mid Y(z)+1\).

For \(x\ge r\), write \(B=\max h_i\). Tightness forces
\[
 r\log B\ \ge\ \sum_i\log h_i\ \ge\
    \sum_{p\le r}(r-p+2)\log p
       = (\tfrac12+o(1))r^2 .
\]
The last equality follows by summing the Chebyshev function and the prime number theorem. Thus any tight list of growing length satisfies \(r\le(2+o(1))\log B\). For sufficiently large \(B\), every group of \(\lceil(2+\epsilon)\log B\rceil\) blocks with sizes bounded by \(B\) gains at least two beyond its baseline when the old cutoff of the group is at least its length. Partitioning a longer ordered collection of successive fresh primes gives the corresponding sum of improvements.

The old-site insertion also permits a finite correction larger than one. If for some chosen prefix sum \(s\) the original old rows already cover \(J\) consecutive sites beginning at \(d+s\), include this entire run before patching the remaining blocks. The actual lower bound becomes \(N+T+J\). Its unconditional use requires a guarantee that the prefix sums reach the start of such an old run.

The Lean source proves finite residual additivity, arbitrary ordered block quotas, the canonical one-extra-site implication, its tight-prefix converse, and the modulus-three two-block corollary with one unit of strict gain. A second module `SubsetSymmetry.lean` states the reflected implication for all splits of every permutation and the enlarged subset-sum conclusion for the actual `Y`. Its separate pinned kernel workflow records any accepted verdict. The general modulus/divisor bound, the even-parity strengthening, and the asymptotic aggregation above are paper deductions. The principal \(Y\)-growth question remains open. The subset-sum/divisibility proof received an independent mathematical review, and no priority is claimed.

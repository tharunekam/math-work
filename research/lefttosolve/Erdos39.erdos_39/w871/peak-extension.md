# Extending a prescribed Sidon prefix to square-root peaks

Let $A(X)$ count the marks at most $X$. Every finite Sidon set extends to a single infinite Sidon set with $A(4p^2)\ge p$ at arbitrarily large primes $p$. A prescribed finite interval can also be held fixed, including its unoccupied integers. In particular, the extension can agree with the 124-band construction throughout its original range. Erdős proved the classical lower bound $1/2$ for the limit superior of $A(X)/\sqrt X$. Krückeberg later obtained $1/\sqrt2$. [Erdős problem 329](https://www.erdosproblems.com/329)

Choose an odd prime $p$ larger than the old cutoff. For $0\le i<p$, adjoin the marks

$$
b_i=2p^2+2pi+(i^2\bmod p).
$$

These $p$ marks lie in $[2p^2,4p^2-p)$. Consecutive ranks have gap greater than $p$. The ordinary prime-ruler theorem recovers both ordered ranks from every positive internal difference. [Prime ruler](OrdinaryRulerGap.lean)

An old pair has gap less than $p$. A pair of new marks has gap greater than $p$ and strictly less than $2p^2-p$. A pair with one old and one new mark has gap strictly greater than $2p^2-p$. Within the mixed range, two different representations would give a nonzero difference of old marks equal to a difference of new marks. The old bound and the new spacing rule this out. The enlarged set is therefore Sidon. [One extension](PeakExtension.lean)

Repeat with primes larger than each previous cutoff and take the union. Any equality of two sums involves four marks and already occurs in one finite stage. The union retains every occupied and vacant position below its initial cutoff. At each new cutoff $X=4p^2$, the $p$ additional marks are all strictly below $X$. The primes tend to infinity. The construction gives a square-root lower bound along this sequence of cutoffs. Growth between the cutoffs remains the open issue for Erdős 39. [Infinite union](PeakSequence.lean) · [Prescribed prefix](PeakPrefix.lean) · [Joint theorem](PeakHorizon.lean)

The gaps between peaks can be quantified for this construction. Just below the next block, at $X=2p^2-1$, every old mark lies below $p$. If there are $k$ such marks, their positive differences give $k(k-1)/2$ distinct integers from 1 to $p-1$. Consequently $k(k-1)\le 2(p-1)$. Along these cutoffs the count is $O(X^{1/4})$. [Kernel proof of the low counts](PeakDipRate.lean) · [Axiom audit](PeakDipsAudit-receipt.json)

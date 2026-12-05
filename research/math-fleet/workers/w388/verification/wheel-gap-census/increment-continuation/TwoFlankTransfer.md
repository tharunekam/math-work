# A two-sided increment bound depending on the actual old width

Let \(N=Y(x)\), \(d=N+1\), choose \(m\ge1\) new primes in \((x,z]\), put \(k=m+1\), and suppose every prime through \(2k\) is at most \(x\). Let \(Q\) be their product. For a unit \(c\bmod Q\) with \(c+d\) also a unit, let
\[
0=\ell_1<\ell_2<\cdots<\ell_k,\qquad 0=r_1<r_2<\cdots<r_k
\]
be the distances to successive integers coprime to \(Q\) to the left of \(c\) and to the right of \(c+d\), respectively. Define the finite integer
\[
C_m(d)=\min_{c,\ c+d\in(\mathbb Z/Q)^\times}
        \max_{1\le i\le k}(\ell_i+r_{k+1-i}).
\]
For every even phase the minimization is nonempty, since at each odd prime at most two choices for the starting residue are forbidden, and at two they coincide. Then the actual growth satisfies **\(Y(z)-Y(x)\ge C_m(d)\)**.

Indeed, endpoints 0 and \(d\) escape every old class of an optimizer. A hit at either would extend its interval. By the Chinese remainder theorem the old classes at primes dividing \(Q\) remove precisely the nonunits of one translated wheel. The old assignment supplies one of the allowed phases \(c\). On its left flank the first \(\ell_i\) new positions have at most \(i-1\) wheel survivors. On its right flank the first \(r_{k+1-i}\) positions have at most \(k-i\). The endpoint at distance exactly \(\ell_i\) or \(r_{k+1-i}\) is excluded, which accounts for the two strict cutoffs. Old primes beyond the wheel can only remove more positions. Assign at most \(m\) fresh primes, one per remaining site, and translate the enlarged interval back to begin at one. The maximizing split yields the asserted lower bound for every old phase.

The new expression is at least \(H(k)\), because its two extreme splits use \(k\) wheel survivors; their actual residues form an admissible tuple (all small primes were sieved, and primes exceeding \(2k\) have too many classes to be filled). The previously formalized one-sided \(H(k)\) transfer and its stronger asymptotic consequences are due to [François Brunel](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/Extension687.lean).

## Exact finite evaluations

| New primes | Wheel | Guaranteed gain and number of even phases attaining this minimum |
|---:|---:|---|
| 1 | 6 | 2 (1), 4 (2) |
| 2 | 30 | 6 (6), 8 (7), 10 (2) |
| 3 | 210 | 8 (5), 10 (29), 12 (54), 14 (16), 16 (1) |
| 4 | 210 | 12 (6), 14 (26), 16 (47), 18 (24), 20 (2) |
| 5 | 2,310 | 16 (9), 18 (111), 20 (529), 22 (479), 24 (26), 26 (1) |

The gain 16 in the three-prime row occurs at \(d\equiv2\bmod210\). There are 15 legal starting wheel phases there; a separate finite replay confirmed that eight of these achieve the minimum. With five new primes the guaranteed gain is 26 when \(d\equiv1262\bmod2310\). Histogram frequencies count residue classes of \(d\). They say nothing about their frequency among actual values \(Y(x)+1\).

The accompanying Python program computes both cyclic neighbor lists from whole periods, preserves a minimizing pair for each even residue, and verifies the tables against an independent JavaScript enumeration. For the genuine three-prime gain of 16 it also tests the 15 permissible combinations of old residue choices at five and seven. At two and three the extremal endpoint constraint forces residue one. The Lean proof uses the latter small certificate and independently interprets a split on the genuine left and right flanks. The attached numerical histograms do not by themselves prove any theorem about the canonical \(Y\).

## Sharpness for prescribed old rows

The two-sided value is sharp for the universal task of retaining an arbitrarily long prescribed, locally maximal old interval at the specified even phase. Choose a minimizing \(c\). For arbitrarily large \(d'\equiv d\bmod Q\), protect the \(2k\) points \(-\ell_i,d'+r_i\), with old interval \([1,d'-1]\). The small-prime residues of the protected points omit a class consistent with the translated wheel. Each prime \(p>2k\) has more classes than protected points. Assign a separate old prime exceeding the entire span to each required old interior site; all remaining old rows may miss every protected point. The claimed old interval is locally maximal because 0 and \(d'\) remain protected. Choose the later primes above this entire span.

If exactly \(j\le m\) protected left sites and at most \(m-j\) protected right sites are included, then the left extension has length at most \(\ell_{j+1}\) and the right extension has length at most \(r_{m-j+1}\). Their sum is at most \(C_m(d)\). With \(m\) new primes larger than the full span, covering more than \(m\) protected points is impossible. This constructs equality for the preservation task, with arbitrary splitting at the two ends; the old locally maximal interval need not be globally optimal.

The polynomial-scale growth of the true maximizer is unchanged by this local sharpness example. The full Erdős 687(i) asymptotic remains open. No priority is claimed for the procedure.

# The 257-support obstruction at positive unit defect

**Theorem.** If a positive integer m satisfies N=4φ(m)=3m+1 and 257 divides N, then N has at least four distinct prime divisors. In particular there are no solutions for pure support {2,257} or for {2,257,r} with any third prime r, regardless of exponent sizes.

Here m>2 since 257 divides N. Thus φ(m) is even and 8 divides N. Also m is odd, 3 does not divide m since φ(m)/m>3/4, and gcd(m,N)=1. The latter equality excludes 257 and r from m. The prime 3 cannot divide N=3m+1. Write F=257 and use r=1 solely as a sentinel for the pure support. Then

    m ≥ M = ceil((8Fr−1)/3),       3/4 < φ(m)/m ≤ (3M+1)/(4M).

For each prime p dividing m, p−1 divides φ(m). Consequently p=1+2^a F^e r^f with a≥1 and e,f≥0. Use only f=0 in the pure case. Distinct actual p give distinct triples by unique factorization. No squarefreeness of m is needed in the Euler product.

## Finite candidate intervals

The companion file `support-257-certificate.py` enumerates 1≤a≤16, 0≤e≤3, 0≤f≤5. It skips 3,F,r and candidates with a proper prime divisor at most 97. Every eligible prime in the box survives. The proof allows composite survivors to remain in the list. Set z=1/r for a third base, and z=0 in the pure case. The total reciprocal sum outside the box is at most

    E = [F/((F−1)(1−z))] · [2^(−16)+F^(−4)+z^6].

Indeed 1/p<2^(−a)F^(−e)r^(−f). Summation over the three exterior strips gives this bound, including intersections more than once. In the pure case the last term is zero and the third dimension contributes factor one.

Start with an integer budget ceil(10^14 E). For every retained candidate p>8192 add ceil(10^14/p). The result divided by 10^14 bounds the total reciprocal mass of primes outside the branch list. The remaining list consists of the retained candidates p≤8192, sorted in increasing order.

At a node put U=A/D equal to the product of (1−1/p) over the factors already selected. Let H bound the reciprocal mass of all undecided factors, including the entire tail. H is computed by adding ceil(10^14/p) for each remaining candidate, then dividing the full budget by 10^14. The interval [U(1−H),U] contains the ratio for every actual solution consistent with the decisions. This follows from the finite-product inequality ∏(1−u)≥1−Σu. The required ratio lies in (3/4,(3M+1)/(4M)]. Prune a node when U≤3/4 or U(1−H)>(3M+1)/(4M). Otherwise visit both branches, corresponding to presence or absence of the next p. A branch containing an artificially retained composite cannot remove the path associated with an actual solution.

The exact comparisons prune all 95 families tested, namely the pure case and the 94 primes 5≤r<521 distinct from 257. There are no surviving supports. The certificate visits 357 nodes in total, at most 15 for any one support. The deepest branch makes seven decisions. In particular r=5 and r=17 need no previously established exclusions.

## Larger third primes

For pure factors the two retained candidates at most 8192 are 5 and 17. Their Euler product times one minus the rigorous remaining reciprocal budget exceeds 752917/1000000. This is a lower bound for the pure factors of every three-base solution, including when either candidate is absent. For all r≥263 the r-bearing factors have reciprocal sum at most

    Σ_{a≥1,e≥0,f≥1} 2^(−a)F^(−e)r^(−f) = F/[(F−1)(r−1)] ≤ 257/(256·262).

Multiplying the certified pure lower bound by one minus the latter loss gives an exact lower bound exceeding 750032/1000000. The certificate compares it directly to (3M₀+1)/(4M₀), where M₀=ceil((8·257·263−1)/3), and verifies a strict excess. Thus this one estimate covers all r≥263. Together with the finite calculation it proves the theorem.

All cutoff, rounding and termination tests use integer or rational arithmetic. This eliminates a family of supports at the single positive unit defect and centre 3/4.

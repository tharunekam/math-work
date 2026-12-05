# Distribution of inputs that repeat a prime summand in a fixed progression

Use the ordered and distinct-prime witness counts H(n) and P(n) from UniquePrimePairs.md. Let C(n)=H(n)−P(n) and let E(X) count n≤X in a fixed progression r modulo M with C(n)>0. A repeated prime means that the same p has two different admissible Fibonacci index pairs. The full classification in EXACT.md shows that each repeated prime contributes exactly one to C(n).

The six isolated duplicate shifts form S={9,14,17,22,30,59}. The remaining shifts are A_t=F_(2t−1)+F_t² for every t≥6, and B_t=F_(2t−3)+F_t² for t≥6 with t≡1 mod 3. Use T=lcm(3, Pisano(M)) and evaluate each family modulo M using a sufficiently large representative. The Pisano period modulo 1 is taken to be 1. Write Q for the odd prime divisors of M. For M=1 it is empty.

Define the following three finite integers.

* J counts family-index residues mod T with gcd(r−d_t,M)=1, counting the two families independently and enforcing the B-family restriction.
* S₁ counts d∈S with gcd(r−d,M)=1.
* L sums, over q∈Q, the number of family-index residues mod T with r−d_t≡q mod M, again counting both eligible families.

Let φ=(1+√5)/2 and let ϕ denote Euler's totient.

| Local condition | Inputs with a repeated prime |
| --- | --- |
| J>0 | Positive lower relative density in r mod M; for every h there are infinitely many n in this progression with C(n)≥h. |
| J=0 and S₁>0 | E(X) ∼ S₁ X/(ϕ(M) log X). |
| J=S₁=0 and L>0 | E(X) = L log X/(2T log φ)+O_M(1). |
| J=S₁=L=0 | The set is precisely the finite set of q+d with q∈Q, d∈S and q+d≡r mod M. |

This gives an exact finite test for an entire progression to have no repeated prime. The last row must apply and its displayed set must be empty. In all rows with J=0 the correction is uniformly bounded by 6+|Q|. As a result unbounded pointwise correction, positive lower relative density of inputs with a repeated prime, and J>0 are equivalent. The explicitly constructed even and odd progressions in UniquePrimePairs.md are in the empty last case.

## Proof

For a fixed eligible d, a representation n=p+d in the progression forces p≡r−d mod M. If this class is a nonunit, an odd prime p in it must belong to Q. If it is a unit, there are infinitely many such odd primes by Dirichlet and their count up to X−d is asymptotic to X/(ϕ(M) log X) for fixed d.

Suppose J>0. Freeze a compatible family-index residue and, as needed, further freeze the two index parities. Its shifts lie on a rational affine ray of admissible pairs, with the same unit residual class throughout. The positive-density theorem in ../density/RATIONAL-RAYS-AND-PROGRESSION-DENSITY.md applies to this ray, also after imposing the finite-index parameter progression used here (equivalently, use its fixed-increment sequence directly). Every resulting p is an actual repeated prime because every selected shift has two admissible pairs.

For the assertion about arbitrarily many repetitions fix h. Take k sufficiently large in Maynard's theorem on admissible affine-linear forms. Further freeze the family index modulo the Fibonacci period of k! and choose k different shifts d_1,…,d_k from the resulting progression. Their residues coincide modulo each prime up to k. Consider the k forms Mz+r−d_i. Translate z by a sufficiently large constant to give positive intercepts. For a prime ℓ dividing M all values are units mod ℓ by compatibility. For ℓ≤k not dividing M the k forbidden z residues coincide, so at least one residue survives. For ℓ>k not dividing M at most k residues are forbidden. These are distinct primitive affine forms with positive leading coefficient and no fixed prime divisor. Maynard's fixed-forms result yields infinitely many z with at least h prime values. For large z these primes are odd and distinct, and their common input n=Mz+r has C(n)≥h. With a translated variable use the corresponding translated n.

Suppose J=0. Every tail witness must use p∈Q, and each such p determines at most one shift at fixed n. Together with the six isolated shifts this proves the uniform bound. The number of tail inputs up to X is O_M(log X), because both families grow exponentially and Q is finite. A unit small shift gives (1+o(1))X/(ϕ(M) log X) inputs. Two distinct fixed small shifts contribute O_M(X/(log X)²) shared inputs by the standard upper-bound sieve for two primes, with the difference fixed. The other isolated shifts contribute only finitely many n because p∈Q. Applying the union bound and the two-term Bonferroni inequality proves the second row.

For the finer estimate when S₁=0, the following exact interlacing gaps are decisive:

    A_t−B_t = F_(2t−2),
    B_(t+1)−A_t = F_(t+1)²−F_t².

Both are positive and tend to infinity. Thus the combined ordered list B_t<A_t<B_(t+1) has gaps tending to infinity. Restricting to admissible B-terms preserves this property. Consequently intervals [d+min Q,d+max Q] for distinct large duplicate shifts are disjoint whenever Q is nonempty. For different q on the same shift the sums differ. Apart from a fixed number of small overlaps, each eligible pair (q,d_t) therefore gives a distinct input. By Binet, each family-index residue mod T supplies log X/(2T log φ)+O_M(1) terms with d_t+q≤X. Summing gives the third row. If L=0, every tail case is impossible by periodicity, giving the exact finite description even at small n.

The result describes multiplicity where prime representations occur. The universal A154258 existence assertion remains open. This note is an analytic deduction from the already established unbounded collision classification and fixed-progression prime results; no Lean verification of the analytic density and prime-cluster implications is claimed.

References: James Maynard, *Dense clusters of primes in subsets*, Compositio Mathematica 152 (2016), 1517–1554, https://doi.org/10.1112/S0010437X16007296. The local Chinese-remainder construction and cited rational-ray second-moment argument are detailed in the companion W47 notes.

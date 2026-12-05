# Survivor offsets for the last sieve rows

Fix the choices for a subset of the primes and let S be the set of surviving sites of the interval. If S is nonempty, write D(S) for the greatest common divisor of all differences b − min S. Put D(∅) = 0. For any modulus p, a single residue class modulo p covers S exactly when p divides D(S). This includes the empty and singleton cases, since every positive integer divides zero.

For two remaining moduli p and q, choose any anchor a ∈ S. Write S(p,a) for the sites outside the p-row through a. The exact criterion is

    q divides D(S(p,a))  or  p divides D(S(q,a)).

Every cover must choose at least one of the two rows through the anchor. Once that row is fixed, the one-modulus criterion decides whether the other row suffices. This tests two GCDs regardless of how large p and q are. More generally, on any nonempty S the cover exists precisely when some p among the remaining moduli leaves a cover of S(p,a) by the other moduli. Ziller and Morack describe branching on the prime covering the next unlabelled position in their Basic Permutation Algorithm. GapGcd.lean states the recursion for arbitrary finite site and modulus sets and gives the two-modulus GCD test. [Ziller and Morack, §2.1, Algorithm 2](https://arxiv.org/abs/1611.03310)

This reduction supports searches across intervals and prime cutoffs. For example, after fixing every old prime except the last, a single D(S) determines at once which candidate new primes can complete the window. Adding a survivor can only reduce this GCD in the divisibility order. One can update it using the difference to the first survivor. There is a restriction on changing the last modulus. If coprime p and q each suffice separately, every difference b−a of two survivors is divisible by pq. Hence pq ≤ b−a for all distinct a<b in S. In particular, if S contains at least two sites in an interval of diameter H, at most one prime greater than √H can finish that profile. This restriction is uniform in all earlier row choices. The formula applies to each fixed small-prime profile. Uniform exclusion on the conjectured interval scale still requires control over every profile.

## A position-sensitive cardinal bound

Choose a block label i(p,b) for each modulus p and survivor b. Count a point b once as exceptional if an earlier point a in S has the same p-residue and block label for at least one p. Among the remaining points, any one choice of covering rows gives an injection into pairs (p, i): assign every point to a covering modulus, and two sites with the same pair would make the later one exceptional. Thus

    |S| ≤ |exceptional endpoints| + sum over p of number of admissible p-blocks.

For [s,s+H] with positive widths L(p), the labels floor((b−s)/L(p)) use at most floor(H/L(p))+1 blocks. The exceptional set is calculated from the original positions independently of the choices of covering residues. If the bound fails for some subset of the survivors, its points cannot all be covered. IntervalCapacity.lean contains both the general and interval versions.

## Executable cross-checks

Running python gap_search.py checks all 208 combinations of subsets of {2,3,5,7} and lengths 0 through 12 against independent enumeration of all residue choices. It also checks the transition from a possible to an impossible cover at lengths 39/40 for x=23 and 45/46 for x=29. These are known finite Jacobsthal values, used here to check the method. The finite search outputs are computational replay evidence. The asymptotic target requires a uniform growing-interval bound.

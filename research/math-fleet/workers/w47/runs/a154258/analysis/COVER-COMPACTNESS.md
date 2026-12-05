# Finite witnesses and the least size of a periodic prime cover

Fix an input parity. Let B consist of the distinct integers F(s)+F(t)² of the opposite parity, with s,t≥2 and at least one of the Fibonacci numbers odd. A prime class is one residue modulo an odd prime. Covers use at most one class for each prime.

For each k, the following are equivalent.

1. A collection of at most k prime classes covers B.
2. Every finite subset of B is coverable by at most k prime classes.

Both the full-cover decision for fixed k and extraction of a finite obstruction when the answer is negative are computable. The bound on the necessary shifts can be very large.

## Proof and witness extraction

Maintain a finite list C of already selected classes with distinct prime moduli and a remaining budget h. Consider the shifts of B missed by C. Whether such shifts exist can be decided on a finite square of index residues: use a common multiple of 6 and of all Fibonacci-pair periods modulo the primes in C. Every residue index has a representative at least two.

If C already covers B, return this cover. If h=0 and some shift remains, return one uncovered shift as an obstruction. Otherwise, pick an uncovered admissible pair (s,t) and a positive common period L as above. The shifts F(s+jL)+F(t)², j≥0, are strictly increasing, have the target parity, and avoid every class in C. Select h+1 of these distinct shifts and call the set U.

Any h further prime classes covering U must include one class hitting two elements x≠y of U. Its prime is an odd divisor of the nonzero integer |x−y|; its residue is x modulo that prime. Thus the possible next classes form a computable finite list. Omit primes already assigned in C; any valid extension must use a new prime for this collision. Recur with each new class added to C and budget h−1. The tree is finitely branching and has height at most k, so it terminates. A successful child gives a full cover. If all children fail with finite obstructing sets U_i, return U together with all the U_i. An h-class extension covering this union would cover U, would contain one of the enumerated collision classes, and would thereby contradict the corresponding U_i. All these finite obstructing sets may be expressed as explicit admissible index pairs.

Starting at the empty C proves the equivalence, with witnesses. One may choose cheaper small uncovered shifts by enumeration in place of the displayed period construction; the construction guarantees termination. This is an adaptive search over the infinite shift family, not a change to the earlier fixed-height numerical receipts.

## An exact arithmetic interpretation

For n of the chosen parity let h(n) be the least number of odd primes needed so that each admissible odd residual n−b≥3, b∈B, is divisible by at least one chosen prime. This minimum exists by factoring the finite set of positive residuals; it is zero for the empty set. Let k* be the least size of a full prime-class cover, with value infinity if no finite cover exists. In the extended nonnegative integers,

    liminf_{n→∞, n of the chosen parity} h(n) = k*.

For the lower bound, whenever there is no full k-cover the finite obstruction above has a largest shift H. For every n≥H+3 of the chosen parity all its shifts have positive odd residuals at least three. A set of k primes dividing all these residuals would cover the obstruction by assigning the class n modulo each prime. Hence h(n)>k throughout this range. For the upper bound, if B has a k-cover choose n modulo its primes by the Chinese remainder theorem, together with the specified parity modulo 2. For every integer in this progression each eligible residual is divisible by one of these k primes, so h(n)≤k for arbitrarily large n.

The number of distinct least odd prime divisors of the residuals is at least h(n). Thus an AP-only exclusion at size k implies an unconditional eventual lower bound of k+1 on that number, even when the proof of the AP exclusion used additional structure or order-statistic constraints. It gives no right to reuse its particular finite search height as the new pointwise threshold. If there is no full finite cover at any size then the number of distinct least prime divisors tends to infinity along all integers of this parity. Conversely, if a finite full cover exists, the least prime factor of every eligible residual on its CRT progression is at most the largest covering prime, so only finitely many values occur along that progression.

## Consequence of the capacity-four search at budget 31

In the unrestricted certified height-10¹⁸ search an omitted class could be replaced by an arbitrary slot covering up to four points. The relaxation found no cover with 31 slots. Therefore a genuine 32-prime cover can have at most one prime above 10¹⁸. If there were m≥2 such primes, their classes together hit at most m distinct sampled shifts, since differences of sampled shifts have absolute value below 10¹⁸. Replace them by ceil(m/4) capacity-four slots, while retaining the other classes (classes of size at most four can use fallback slots themselves). The relaxed budget becomes 32−m+ceil(m/4)≤31, a contradiction.

If a minimal 32-cover does contain one prime p above the sample height, freeze all other primes and take one missed admissible pair. Holding t fixed and stepping s by a common multiple L of 6 and their periods must give the same Fibonacci value modulo p at every s in the resulting sequence, because p alone covers those lifts. In a fixed-parity semisimple Fibonacci orbit, any specified value has at most two preimages. Equivalently, in a splitting field the rotating variable x=α^s satisfies a quadratic x²−w F(s)x−(−1)^s=0. Thus α^L has order at most two and T_p divides 2L. This bounds even a sole remaining prime by the finite set dividing gcd(F(2L), F(2L+1)−1). The combinatorial obstruction and the orbit argument concern divisibility and do not by themselves establish primality of a residual.

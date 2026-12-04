# Prescribing a successful offset and arbitrarily many failures

Write τ(x) for the number of positive divisors of x. The Erdős 647 budget at offset i is τ(n−i) ≤ i+2. Let W be any prescribed positive integer, for example 360360. Choose a positive successful offset i and any finite set B of distinct positive offsets different from i. For each b in B prescribe an arbitrary integer threshold T_b ≥ 0.

**Theorem.** There are arbitrarily large positive multiples n of W with n−i=i p for a prime p>i, so τ(n−i)=2τ(i)≤i+2, and with τ(n−b)>T_b for every b in B.

**Proof.** Take K at least i and all b. Put L=(W K!)². For each b choose a finite set S_b of distinct primes strictly larger than both K and every prime divisor of W, with 2^|S_b|>T_b. Choose these sets disjoint. Write U_b for their product and U for the product of all U_b. The Chinese remainder theorem gives n₀ positive with n₀≡0 mod L and n₀≡b mod U_b for each b. Increase n₀ by LU until n₀>2K.

On the progression n=n₀+LUt the quotient (n−i)/i is A+Ct with A=n₀/i−1 and C=LU/i. Every prime ℓ dividing L/i has A≡−1 mod ℓ. Every prime ℓ dividing U_b is larger than K and divides no i. Since iA≡b−i mod ℓ and 0<|b−i|<ℓ, this ℓ does not divide A either. Therefore gcd(A,C)=1. Dirichlet's theorem on primes in an arithmetic progression gives arbitrarily large p=A+Ct. The corresponding n satisfies n−i=i p, and τ(i p)=2τ(i) when p>i. Every proper positive divisor of i is at most floor(i/2), hence 2τ(i)≤i+2, including i=1. Each n−b is a positive multiple of the squarefree U_b, so it has at least 2^|S_b| divisors. This proves all assertions at the same n.

This shows precisely what a single successful offset can force. However many other specified offsets are examined, their divisor counts may all be simultaneously larger than independently prescribed bounds on an infinite progression of candidates whose chosen offset actually meets its budget. W13 gave the special case of an actual prime at offset one and a true failure at offset two, along with additional smooth-part estimates. This theorem treats arbitrary finite prescribed failures and does not assert those extra estimates. The use of Dirichlet is unconditional. [Mathlib's Dirichlet theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/PrimesInAP.html)

## Several successful offsets

Let I and B be any disjoint finite sets of positive offsets with I nonempty. The same construction gives a progression n=n₀+LUt on which every b in B has τ(n−b)>T_b. For each i in I consider the integer linear form L_i(t)=(n−i)/i. The joint family is admissible. A prime dividing L is retained in L/i for every i≤K, because L=(W K!)² and each i divides W K!. At such a prime all forms equal −1. At a prime ℓ of U_b, all normalized differences b−i are nonzero. At any other prime ℓ dividing none of L and U there are at most |I|≤K forbidden residues, while ℓ>K since all primes at most K divide L. Thus some residue always survives. The forms are distinct, with no coinciding rational roots. Dickson's conjecture would produce infinitely many t with all L_i(t) prime. It would therefore realize any finite prescribed pattern of success and failure with any desired lower bounds on the failed divisor counts. In particular a universal bound K on the first failing offset for all endpoints n>24 would contradict this prime-tuples conjecture. This implication is conditional and cannot settle the original problem. The elementary admissibility computation is unconditional.

## Propagating an actual prime cofactor to arbitrary later offsets

Suppose n−i=a p with p prime, and i<k<n. Write h=k−i. If p does not divide h, then

    gcd(n−k,h) = gcd(n−i,h) = gcd(a p,h) = gcd(a,h).

This applies whenever h<p. In particular, if multiple offsets i meet this condition and D=lcm_i(k−i), then gcd(n−k,D)=lcm_i gcd(a_i,k−i), by the exponentwise distributive identity min(v,max(v₁,…,v_s))=max_i min(v,v_i). At any prime dividing a displacement, the required valuations are determined to the resolution of that displacement.

If p≥2a and k is a failing shift, then p cannot divide n−k. Otherwise n−k=b p with 0<b<a, so p does not divide b and τ(n−k)=2τ(b)≤2b<p. But p divides (n−i)−(n−k)=k−i, so p≤k−i≤k, which rules out failure. Since p divides n−i, it also cannot divide k−i when k is a failure. Thus the gcd identity applies simultaneously to every such source i at every failing k without an upper bound on the displacement.

The proposed Lean source `CrossShift.lean` encodes the single-source divisibility equivalence, its gcd corollary, the short-displacement case, and the prime exclusion at every failed predecessor. This source still needs a compiler receipt. The arbitrary-pattern results above are ordinary mathematical statements. These results identify constraints on a potential failure. They provide neither a full good endpoint nor a proof that every n>24 has a failing shift.

### A small exact instance

At n=23,063,040=64·360360 the counts at offsets 1 through 7 are respectively 12, 4, 8, 24, 8, 16, 32. Thus exactly the second offset succeeds among the first seven. The corresponding factorizations are 31²·103·233, 2·11531519, 3·673·11423, 2²·19·73·4157, 5·787·5861, 2·3·167·23017, and 7·17·29·41·163. Trial division up to the integer square root verifies each prime factor.

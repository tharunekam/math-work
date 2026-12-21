# Reverse exclusion from any fixed k divisors

Let D be any k distinct positive integers d congruent to 4 modulo 5. Among primes p≤X with p≡1 modulo 5, those with no positive s satisfying both d | sp+1 and 5s | p+d for any d in D number

    O_D( X / (log X)^(1+k/2) ).

The estimate applies in particular to the registered masked prime set. The constant may depend on all of D. The argument below strengthens the prime-multiplier estimate in [reverse-prime-density.md](reverse-prime-density.md) through composite multipliers. The divisor-residue subgroup viewpoint also appears in the independent fixed Egyptian-offset work on the worker branch. Here it is applied to the reverse nested disjunct alone.

## Divisor residues and their stabilizers

Discard input primes dividing L=lcm(5,D), then fix a reduced class p=a modulo L. For each d in D set y_d=(p+d)/5, G_d=(Z/dZ)^× and c_d=−a⁻¹ mod d. Since d is coprime to 5 and p, the positive divisors of y_d are units modulo d. An arbitrary divisor s of y_d in the class c_d is a reverse witness for p at d. Thus the set A_d of residues of all positive divisors of y_d omits c_d. If c_d is 1 there are no survivors in this input class.

Factor y_d, repeated prime factors included. The set A_d is the set of products of arbitrary sublists of the resulting residues, with the empty product included. Define H_d as the stabilizer of A_d under multiplication by G_d. It is a proper subgroup: A_d contains 1, and a nonempty G_d-invariant subset of G_d is all of G_d. Put i_d=[G_d:H_d]≥2.

There are at most i_d−2 prime factors of y_d outside H_d, counted with multiplicity. To prove this, pass to G_d/H_d and form the sets of attainable products as the prime factors are added. Their final set A' is nonempty and has at most i_d−1 elements because A_d omits the whole coset c_d H_d. Its stabilizer is trivial since the inverse image of A' is A_d. A prefix set stabilized by g remains stabilized by g after adding any later factor t: multiplication by g preserves the union B∪tB, using commutativity. In a finite group, containment gB⊆B is equivalent to equality. Consequently each factor having a nonidentity image in G_d/H_d increases the attainable cardinality by at least one. Starting from one element proves the bound. In particular, whenever i_d=2 all prime factors of y_d lie in H_d, with no exceptions. The generic cardinal-growth argument is encoded in `NestedSubproductStabilizer.lean`. Its native status is tracked separately from the finite computation below.

## Counting inputs with bounded exceptions

Fix all the subgroups H_d. This incurs a finite factor depending only on D. For every sufficiently large prime q not dividing L, forbid residue zero and forbid residue −d for each d such that q mod d lies outside H_d. All the indicated residues are distinct. Mertens' theorem in the fixed progressions gives sieve dimension

    κ = 1 + Σ_{d∈D}(1−1/i_d).

For each surviving p>sqrt(X), at most K=Σ(i_d−2) distinct sieving primes can nevertheless occupy forbidden nonzero residues: such a prime q divides y_d because q≠5, and is outside H_d. Fix z=X^(1/(4(K+1))). Group p by the distinct exceptional primes q≤z and, for each such q, its particular forbidden residue −d. There are at most K primes, and their product m is at most X^(1/4). The possible assignments of a nonzero forbidden residue given m are bounded by a constant depending only on D. Each assignment places p in one residue class modulo m by CRT.

For p=mt+b, t ranges over an interval of length O(X/m). At each prime q≤z coprime to mL the affine map on t preserves the number of forbidden residues. Apply the arithmetic large-sieve bound proved in [reverse-prime-density.md](reverse-prime-density.md) to this progression after removing the at most K divisors of m from the sieving primes. Since we omit a fixed initial segment so each ν(q)/q≤1/2, deleting these factors changes the lower bound on the Euler product by at most 2^K. Choosing the small-prime product cutoff as a sufficiently small fixed power of X, below z and a small power of sqrt(X/m), gives the uniform bound O_D(X/(m (log X)^κ)). No theorem on primes in a growing modulus m is needed. The prime number theorem and Mertens theorem are used only at the fixed moduli dividing L.

Summing over m contributes at most O_D((1+log log X)^K), by the ordinary harmonic sum over primes. If every i_d is 2 then K=0 and κ=1+k/2. Otherwise κ≥1+k/2+1/6. This fixed extra logarithmic power absorbs the bounded loglog factor. Add the finitely many input classes and subgroup choices, the input primes dividing L, and p≤sqrt(X). This gives the asserted upper bound.

## Finite verification

`verify-stabilizer-dag.py` exhausts every attainable divisor-residue set for d=4,9,14,19,24,34. For each of the 4,554 states it computes the exact stabilizer, verifies stabilizer inclusion along all 73,241 strict edges, and computes the maximum number of outside factors by dynamic programming for each fixed final stabilizer. All computed maxima obey i−2. The computation also checks that index two always permits zero outside factors. Identity and other non-growing factors may occur arbitrarily often; their stabilizers propagate to every successor, which proves their exclusion from the count even on paths of unbounded length. The finite graph receipt is in `stabilizer-dag.json`.

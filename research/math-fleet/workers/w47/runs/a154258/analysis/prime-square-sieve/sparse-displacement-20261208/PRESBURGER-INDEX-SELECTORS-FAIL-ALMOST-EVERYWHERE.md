# No fixed Presburger selector for alternative Fibonacci indices on almost all prime-square inputs

Let n=m²+F_i+F_j² be an original eligible input in the prime-square shell m²<n<(m+1)². Fix a finite list of pairs of rational affine forms of i and j, with optional integer floors. A rule may inspect the entire input to select any pair from the list. Fix K≥1 and L(m) tending to infinity. For a proportion tending to one of primes m in (X,2X], all but a vanishing proportion of the distinct eligible offsets have the following property for every supplied representation and every pair on the list. If its alternative indices s,t are valid and the residual r=n−F_s−F_t² is positive, then either r=m² or r has at least K distinct proper prime divisors below m and L(m). Both outcomes exclude this alternative from the original H2 condition. The forms may mix the two input indices and may move both of them by unbounded distances.

This also applies to each fixed pair of indices selected by a function definable in ordinary Presburger arithmetic with inputs (m,n,i,j). In this language one may use integer addition, order, fixed constants, congruences, and first-order quantifiers. Thus even access to the full values m and n in such a selector does not produce admissible witnesses on a positive proportion of the original inputs in this limit.

## Turning a bivariate character sum into univariate sums

After partitioning by fixed residue classes, write i=v a+i₀ and j=v b+j₀ for a common denominator v. Both proposed indices are then integral affine forms in a,b. Fix the parities of a and b. On these parity classes Binet's formula makes

    F_s + F_t² − F_i − F_j² = P(α^a, α^b)

for a fixed bivariate Laurent polynomial P over ℚ(√5), with α=(1+√5)/2. Signed coefficients of the affine forms are allowed by extending the recurrence to negative indices. There are only finitely many such polynomials for the given list. If P=0 identically in characteristic zero, the actual residual is m² throughout that class. For every other polynomial collect its equal monomials, keeping its nonzero coefficients.

For each nonempty support choose an integer h for which the weights A+hB of the exponent pairs (A,B) are pairwise distinct. Only finitely many h are forbidden by pairwise coincidences. Choose a finite Galois number field E containing square roots of α and of the coefficient of the unique largest-weight monomial for each polynomial. For a nonzero constant polynomial include a square root of that constant. Exclude the finitely many primes where its coefficients have poles or a required nonzero coefficient vanishes. When q splits completely in E, all the selected coefficients are squares in the residue field. In particular every constant nonzero P is a nonzero square.

For a nonconstant P at one such prime, condition a,b separately modulo a fixed even U. Then x=α^a and y=α^b run independently on square cosets of H=⟨α^U⟩. The substitution z=y x^(−h) is a bijection of the product of cosets onto the product of the original x coset and the corresponding z coset. In particular x is still uniform conditional on z. At fixed z,

    P(x,z x^h) = Σ_(A,B) c_(A,B) z^B x^(A+hB).

Its leading coefficient is the fixed square c times a power of the nonzero square z. Its exponent width is bounded independently of q and z. The distinct weights prevent cancellation at every z. Apply the uniform Laurent-polynomial estimate proved in RATIONAL-AFFINE-INDEX-REPLACEMENTS.md. When the unique support consists of one monomial, this directly gives squares everywhere. Otherwise take |H|>20(D+2)√q, where D is the largest exponent width for the finite list. For every z, at least one third of x are nonzero-square points. Averaging over z gives the same lower bound on the full two-index product. The argument uses a one-variable distinct-root Weil estimate and an exact finite change of variables.

## From the product average to the original H2 alternatives

Use the completely split test-prime groups and the Fibonacci rank theorem from UNIFORM-INDEPENDENT-REPLACEMENTS-BOTH-COORDINATES.md. Choose U after E so it contains its required conductor and every fixed lookup modulus. At each inductive step the eligible primes have divergent reciprocal sum, after excluding the density-zero set with rank too small for the fixed value of D. Within each group its total weight is between 1 and 2. Conditional on both index classes modulo U, the residue vectors of (a,b) for different groups are independent by applying CRT separately to the two indices. Hence the group-weight moment bound in ADAPTIVE-INDEX-INFORMATION-LOWER-BOUND.md applies to P just as it did to one-index translations. For fixed N the exceptional mass in each nonzero-polynomial class is at most 2(15/16)^N for sufficiently large X. In the zero-polynomial classes the original second candidate is explicitly prohibited since its residual is m². Equality of a positive residual to a detected q allows at most one m after both indices have been specified. The finitely many test primes can be placed below m and L(m).

Pass from the rectangular pair count to the distinct eligible offsets by charging any offset with an exceptional representation to one exceptional supplied pair. The uniform lower bound of order (log X)² for the number of distinct original offsets per root gives the density statement by Markov's inequality. A finite union covers arbitrary choices among the listed pairs. The unrestricted H2 theorem remains open.

## Functions of the full root and input in Presburger arithmetic

Cluckers's cell decomposition theorem gives a finite partition on which a definable integer-valued function is a rational affine form, restricted to the relevant congruences. Apply it to each component and refine the two partitions. On a given cell each proposed index has the form

    A n + B m + C i + D j + E

with fixed rational coefficients. A valid alternative with positive residual has 2≤s,t=O(log X) since each of F_s and F_t² is smaller than n=O(X²). The original i,j are also O(log X). If A≠0, the n term has magnitude of order X² and dominates all other terms. If A=0 and B≠0, the m term has order X and dominates the remaining terms. Thus every cell occurring with a valid alternative at arbitrarily large X has zero n and m coefficients in both output components. The finitely many remaining affine pairs depend only on i and j. The geometry of the cells imposes no additional hypothesis on the proof because the finite-list theorem already allows a selector to choose the cell after seeing the entire original input.

For the precise piecewise-affine definition and theorem see Raf Cluckers, *Presburger sets and p-minimal fields*, Definition 1 and Theorem 1, pp. 2–3 of the preprint: https://arxiv.org/pdf/math/0206197. For the distinct-root character bound used in the Laurent proof see *Explicit constructions of Diophantine tuples over finite fields*, Lemma 2.1: https://doi.org/10.1007/s11139-024-00888-5.

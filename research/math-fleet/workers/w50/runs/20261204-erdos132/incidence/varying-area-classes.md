# Varying area square classes at polynomial squared-distance height

Write n for the number of sites, R for the count of distances of multiplicity at most n, and fix D. Suppose one positive normalization of squared distances gives integer labels L. Suppose every rare label is positive and at most n^D. For three anchors with normalized labels a,b,e, write their nonzero discriminant as 4ab−(a+b−e)²=c t², where c is a positive integer and t is a nonzero rational. The statement depends only on the metric. The square-free part is one possible choice for c.

The desired rare count m requires k=(2D+1)(m−1)+1. Put h₀=0 and hₖ₊₁=1+3hₖ, so 2hₖ=3^k−1. Take n≥max(2,4c). If (4c)^(2hₖ)<n, then R≥m. In particular the implication holds along every growing sequence with fixed polynomial height and c=n^{o(1)}. Both the class and the configuration may vary along the sequence.

To bound the needed inert primes, start with s=1 and take a prime divisor p≡3 mod 4 of 4cs²−1. Then p∤s, c≡(2cs)² mod p, and p≤4cs². On replacing s by ps the new product is at most 4cs³. Induction bounds the product of k primes by (4c)^hₖ. The earlier integer-norm, congruence-diameter and product bounds now apply uniformly. The rational integral-frame reconstruction multiplies the normalized labels by 4c times one rare anchor label and raises their allowed exponent to 2D+1.

The exact replay constructs and checks 736 bounded fresh-prime steps for 320 parameters. It checks 14,000 nondegenerate normalized anchor triangles and 154,000 intrinsic frame identities exactly. Factorizations whose candidate product exceeded one billion were skipped by this finite numerical test. No such cutoff occurs in the theorem.

The variable-coefficient result is a Lean source candidate; the pinned kernel pipeline must accept its dependencies and all final declarations.
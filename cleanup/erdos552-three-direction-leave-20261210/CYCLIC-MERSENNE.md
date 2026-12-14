# Cyclic Mersenne orders: exact three-direction leaves from Golomb's logarithm

Continuation of #810 and the even-regular-forbidden-orders scope, generation 20. Owner W9061569 and separate spanning-factor owner W103 remain unchanged. The input is AFFINE-FIBER-NORMS.md and TRANSLATION-FROBENIUS.md (checkpoint c2047986b9ecc6c9fc2a6384e206b628db16b87f). The construction below is an adaptation of the classical Golomb G2/Logarithmic Costas construction, not a claim of priority for the Costas map; see Golomb and Taylor, "Constructions and properties of Costas arrays", Proceedings of the IEEE 72 (1984), DOI 10.1109/PROC.1984.12994. The new scope is its application to the exact cyclic reflection graph and the completeness check at 23 and 31.

## Infinite construction

For every m >= 2, put q=2^m-1 (not required to be prime or a prime power) and R=Z/qZ. Let L be the finite field of order 2^m and g a generator of its multiplicative group. For x in R other than 0, define
    h(x)=log_g(1+g^x).
The log is well-defined and nonzero: g^x is neither 0 nor 1, and in characteristic two 1+g^x is neither 0 nor 1. Addition of 1 is an involution of L minus {0,1}; consequently h permutes R minus {0}. Also
    h(-x)=h(x)-x
by 1+g^(-x)=g^(-x)(1+g^x).

Define F(0)=0 and F(x)=2h(x)-x for x!=0. Then F(-x)=F(x), and F(x)+x and F(x)-x are permutations of R: on nonzero inputs they are 2h(x) and 2h(-x), respectively; multiplication by 2 is invertible since q is odd.

For each r!=0, take x,y!=0 with x-y=r. The h-difference is the discrete logarithm of
    (1+g^r z)/(1+z),  z=g^y, z not in {0,1,g^(-r)}.
This fractional-linear expression is injective: equality at z,w, after cross multiplication, gives (g^r-1)(z-w)=0, hence z=w. It cannot equal 0 (excluded numerator), 1 (since g^r!=1 and z!=0), or g^r (since g^r!=1). There are q-2 possible z and exactly q-2 nonzero field elements other than 1,g^r. Thus h(x)-h(y) takes every value of R other than 0,r exactly once. Multiplication by 2 followed by subtraction of r proves that F(x)-F(y) takes every value of R other than -r,r exactly once.

On R^2 join (s,t) to (r,F(r-s)-t) for r!=s. The evenness of F makes this symmetric, with no loops, and each vertex has exactly q-1 neighbors, one in each other fiber. Different vertices of the same fiber have no common neighbor because the matching to each other fiber is injective. For s!=r, the common neighbors of (s,t),(r,u) correspond exactly to h outside {s,r} with
    F(h-s)-F(h-r)=t-u.
The difference theorem gives either zero or one, with zero exactly when t-u is r-s or s-r. Thus the graph is C4-free and its leave is precisely the union of the three cyclic subgroup directions s=constant, s+t=constant, s-t=constant. The pairwise intersections are trivial because 2 is a unit in R. When q is prime these are literal affine-field directions; for composite q this is a cyclic-group construction, not an affine-plane claim. In particular q=15,63,255 and all composite Mersenne orders are allowed. The order q^2 and degree q-1 are unbounded without needing infinitely many Mersenne primes.

Further, for any even k with 0<=k<=q-1, choose any set D of k nonzero residues closed under negation and retain only edges with r-s in D. This is a spanning simple k-regular C4-free graph at order q^2, no factor theorem needed. For any fixed c>=0 and all sufficiently large m, take k=q-c-1 if c is even and k=q-c-2 if c is odd. Then k is even, k>=4, and (k+c+1)^2<=q^2<(k+c+3)^2. This attains ONE order in each such band along an unbounded subsequence of k; it does not show every band order is attainable or refute H2 (which only requires some missing order at some arbitrarily high degrees).

## Exact count of distinct logarithmic functions

The phi(q) choices of generator give precisely phi(q)/m distinct F functions with the coordinates fixed. Frobenius replacements g->g^(2^j) give the same h, hence the same F. Conversely, equality of F implies equality of h since 2 is invertible in R. If g and g' have equal h, the multiplicative bijection sigma(g^x)=g'^x extended by sigma(0)=0 respects addition by 1: for z nonzero other than 1 this is exactly the equality of h, and for z=0,1 it is immediate. For arbitrary a,b with b!=0, multiplicativity and the addition-by-1 identity give sigma(a+b)=sigma(b)sigma(1+a/b)=sigma(a)+sigma(b); the b=0 case is immediate. Thus sigma is a field automorphism and hence a power of Frobenius. Every generator has orbit of length m (its order is q, and 0<2^j-1<q for 0<j<m). Replacing g by its inverse negates F because h_{g^{-1}}(x)=-h_g(-x)=x-h_g(x). For m>=3, inversion is not a Frobenius replacement since 2^j+1<q for 0<=j<m. There are phi(q)/(2m) functions up to sign. For m=2 the single F is zero.

## Independent exact finite search

For an odd prime q=3 mod 4, write n=(q-1)/2 and use i=1,...,n as representatives of nonzero residues up to sign. An arbitrary even F on nonzero residues is determined by f_i=F(i); the values at 0 are not involved in its difference constraint. For each unordered pair i,j, the four ordered differences with input signs, together with their reversals, occupy precisely the two cells
    (absmod(i-j), absmod(f_i-f_j)),
    (absmod(i+j), absmod(f_i-f_j))
in the n by n array of nonzero absolute difference representatives. The row labels are nonzero and distinct since i,j are distinct modulo sign and q odd. For f_i=f_j, the zero output difference would repeat the already unique within-pair difference at the same row, which is forbidden. The difference condition is therefore exactly that every off-diagonal cell be occupied once and no diagonal cell be occupied. Each unordered pair occupies two distinct cells; there are 2*binom(n,2)=n(n-1) cells, so no duplicate and no diagonal imply full coverage. A column permits n-1 cells, hence at most (n-1)/2 pair assignments of that output absolute difference; this is a valid pruning bound.

The search normalizes f_1=0 by a common translation, which preserves all differences. Since f_2 differs from f_1, when n>=2 negate the entire output if needed so that f_2 is in 1,...,n. For every complete vector, the nonzero-input values i+F(i) are distinct by the forbidden diagonal condition and the within-pair distinction. They omit one residue M. Translating every nonzero F by -M and assigning F(0)=0 gives a full permutation x+F(x); evenness gives the second permutation x-F(x). This normalization is unique. Thus the search includes every exact ansatz up to sign, with no arbitrary fixing of the omitted residue before search. The backtracker tries all remaining output values at a minimum-domain unassigned index, rejecting only a zero output difference, diagonal cell, duplicate cell, or the proven column capacity. Every leaf is independently checked using the full row permutations and every ordered-difference list. The q=3 control has one solution (sign fixed).

Local exact C++ search results:
- q=3: 1 node, 0 trials, 1 solution.
- q=7: 3 nodes, 11 trials, 1 solution up to sign.
- q=11: 7 nodes, 149 trials, 0 solutions.
- q=19: 548 nodes, 23,266 trials, 0 solutions.
- q=23: 5,011 nodes, 289,743 trials, 0 solutions. This excludes a field passing the previous q=7 mod 8 test, but only for the translation-invariant reflection ansatz.
- q=31: 466,465 nodes, 45,055,788 trials, 3 solutions up to sign. Their normalized representatives are:
  (4,8,24,16,30,17,6,1,23,29,27,3,15,12,2)
  (6,12,19,24,22,7,28,17,21,13,26,14,11,25,3)
  (8,16,18,1,11,5,20,2,26,22,13,10,21,9,4).
The separate Python finite-field arithmetic implementation generates exactly these functions and their negatives at q=31, and checks the full graph common-neighbor identity, not just the backtracking constraints. Therefore the ansatz is classified at q=31 and excluded at q=23 by finite exhaustive computation, not by Lean.

The mathematical construction is uniform; the regression is finite. This result is not a proof or disproof of the registered H2 or the root. It is not independently owner-reviewed or fully kernel-checked. No official filing or root credit is requested.

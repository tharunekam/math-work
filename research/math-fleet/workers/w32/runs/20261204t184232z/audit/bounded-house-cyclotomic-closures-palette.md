# Fixed-house cyclotomic closures give linearly many actual cross distances

Status: ordinary mathematical theorem for a restricted family, not a Lean
verification or a solution of unrestricted Erdős 661. There is no lattice
volume hypothesis, balance of conjugates assumption beyond a bounded
house, or bound on the field degrees of the individual points.

## 1. Bounded sums from a finite coefficient set

Fix a finite set E of nonzero complex coefficients. For an integer k>=0
write S_k(E) for the complex numbers representable as a sum of at most k
terms e xi, where e belongs to E and xi is a root of unity. Include the
empty sum 0; repeated coefficients and roots are allowed.

For each k and E there exists a number C(k,|E|), independent of the
actual coefficients, such that any two n-point sets A,B in the complex
plane satisfying A subset S_k(E) have

    |{|a-b| : a in A, b in B}| >= n/C(k,|E|).                        (1)

Only one color needs to satisfy the hypothesis, and the second color
can contain arbitrary complex numbers. We prove this for n>=2; for n=1
it is immediate. Distinctness/disjointness of the colors is not needed.

First fix a length j with 1<=j<=k, a coefficient tuple e_1,...,e_j
from E, a center b and a radius r>=0. The torsion tuples giving
sum z on that circle lie on the complex Laurent hypersurface

    f=(sum_i e_i X_i-b)(sum_i bar(e_i) X_i^(-1)-bar(b))-r^2=0.       (2)

Multiplication by product_i X_i gives an ordinary polynomial of total
degree at most j+1, with the same zero set in the torus (C^*)^j.
For j>=2 it is nonzero: a term X_i/X_h with i!=h has the unique
nonzero coefficient e_i bar(e_h). For j=1 and b!=0 the Laurent
polynomial is nonzero as well. At the step below b not in S_(k-1)(E)
always implies b!=0.

We use I. Aliev and C. Smyth, "Solving algebraic equations in roots
of unity", Theorem 1.1, section 1.1:
https://www.pure.ed.ac.uk/ws/portalfiles/portal/530637/aliev_smyth.pdf

For a nonzero complex polynomial of total degree D in j>=2 variables,
the number of maximal torsion cosets on its hypersurface in the
algebraic torus is bounded by c_1(j) D^{c_2(j)}. This counts all
dimensions including isolated torsion points; the constants do not
depend on the coefficients. Every torsion solution belongs to a maximal
torsion coset. For j=1 the elementary polynomial-degree bound suffices.
We only need the existence of the uniform finite bound, not its large
explicit numerical value.

On a torsion coset write X_i=xi_i t^{v_i}, where xi_i are roots of unity,
t ranges over an algebraic torus, and the v_i are integer vectors.
On its compact unit torus, equation (2) says that the Laurent polynomial

    g(t) = sum_i e_i xi_i t^{v_i} - b

has constant absolute value r. Such a polynomial is identically zero
or a single monomial after combining equal exponents. Indeed restrict
to a one-parameter compact subtorus chosen so that the finitely many
distinct exponents have distinct pairings with the chosen integer
direction. If there were at least two surviving exponents, the
coefficient at the difference of the largest and smallest integer
frequencies of |g|^2 would be nonzero, contradicting constancy.

If the geometric sum z=sum_i e_i xi_i t^{v_i} varies on the coset,
g must have a nonconstant monomial, so its constant coefficient is zero:

    b = sum_{i:v_i=0} e_i xi_i.

A varying sum has at least one v_i!=0. Hence this writes b using at most
j-1 terms from E. We have proved: if b is outside S_(k-1)(E), then
every maximal torsion coset from every hypersurface (2) maps to just
one geometric sum z. This remains true if many parametrizing tuples
represent the same complex number.

Summing the uniform coset bound over 1<=j<=k and the <=|E|^j choices
of coefficient tuple, and adding 1 for the empty sum, gives a constant
M(k,|E|). Every circle centered at b outside S_(k-1)(E) contains at
most M(k,|E|) distinct points of S_k(E).

Prove (1) by induction. For k=0 there is no n>=2 set inside S_0.
If B has an element outside S_(k-1), pin at that element and use the
preceding per-circle bound on A. Otherwise B subset S_(k-1), so swap
the two colors and invoke induction. Taking the maximum of the finitely
many constants encountered proves the theorem. For a positive fraction
of one color inside S_k, restrict to that subset and trim the opposing
color to the same size to get the corresponding fractional conclusion.

The case E={1},k=2 admits the much better explicit bound of 67 points
per nonexceptional pin-circle by Beukers--Smyth; see the separate
small-house threshold note, blob fb0f692531ea6b7a2ffe61124852e425fa04e9b3.

## 2. All bounded-house cyclotomic integers

A cyclotomic integer is an algebraic integer in Q(mu_infinity). For
an algebraic number x let house(x)=max_sigma |sigma(x)|. J. H. Loxton,
"On the maximum modulus of cyclotomic integers", Acta Arithmetica 22
(1972), 69--85, Theorem 1 on printed page 69:
https://matwbn.icm.edu.pl/ksiazki/aa/aa22/aa2216.pdf
DOI: https://doi.org/10.4064/aa-22-1-69-85

If N(x) is the minimum number of roots of unity summing to the
cyclotomic integer x, Loxton proves a lower bound on house(x)^2 of
the form c N(x) exp(-a log N(x)/log log N(x)) for each fixed a>log 2
(with the usual separate conventions at tiny N). The right side tends
to infinity. Therefore for every fixed R there is k(R)<infinity with

    house(x)<=R  =>  x in S_(k(R))({1}).                             (3)

The integer need not lie in a fixed finite cyclotomic field.
Combining (1) with (3) gives an actual linear cross-distance bound
c_R n whenever one color consists of cyclotomic integers of house <=R.
In particular no fixed-house construction in abelian number fields
over Q, even of varying unbounded degree, can yield o(n/sqrt(log n));
these fields lie in Q(mu_infinity) by Kronecker--Weber. The result
does not assume the opposing color is algebraic.

## 3. A fixed ground field followed by arbitrary cyclotomic extensions

A trace argument gives a useful stronger scope. Let k_0 be any one
fixed number field with a chosen embedding into C, set
E_0=Q(mu_infinity), and let L=k_0 E_0. This is the field obtained by
adjoining all roots of unity to k_0. Although E_0 is infinite over Q,
L/E_0 is finite separable.

Choose an E_0-basis b_1,...,b_s of L from O_(k_0), which spans L over
E_0, and let b_1^*,...,b_s^* be the dual basis under Tr_(L/E_0).
Choose a positive rational integer m so that each m b_i^* is an
algebraic integer. These finitely many elements, and m, depend only
on the fixed ground field and the chosen bases.

For x an algebraic integer in L of house <=R, set

    c_i = Tr_(L/E_0)(m b_i^* x).

Each c_i is a cyclotomic integer: it is a sum of algebraic integers
under the s embeddings over E_0 and belongs to E_0. Its absolute house
is at most s house(m b_i^*) R; this remains true after any Q-embedding
of the finite field generated by the terms, since each conjugate trace
is a sum of s conjugate products with these same bounds.
Trace duality gives exactly

    x = sum_i (b_i/m) c_i.                                          (4)

Each c_i has bounded root-sum length by (3), uniformly over x.
Formula (4) places every such x in S_K(E) for a fixed K=K(k_0,R)
and the finite coefficient menu E={b_i/m : 1<=i<=s}. Applying (1)
proves

    |D(A,B)| >= c_(k_0,R) n                                        (5)

whenever A consists of bounded-house integral elements of k_0 E_0
and B is any n-point complex set.

A fixed rational denominator D poses no exception: if D A consists
of integral elements of house <=D R in the same field, scale both
colors by D. Their cardinalities and number of distinct distances
are unchanged, so (5) applies with c_(k_0,DR).

The field in (5) is specifically k_0 Q(mu_infinity). It is not in
general the entire maximal abelian extension of k_0. No conclusion
uniform over varying ground fields k_0, varying R, growing denominator,
or arbitrary nonabelian CM fields follows without additional work.

The arithmetic inputs here are ordinary published theorems and the
trace reduction above. This note does not change the accepted 238
Lean declarations or the status of the exact upstream conjecture.

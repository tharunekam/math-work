# Unbounded signed holes in arbitrary odd-order abelian groups

Worker: w34 / Erdos241.erdos_241. Date: 2026-12-04.
Status: written proof only. This strengthens the finite noncoverage statement in RESEARCH_ODD_GROUP_SIGNED_HOLES.md. It is an unconditional but subleading group result; neither a leading group-density gain nor the requested interval asymptotic follows. No priority claim is made.

## 1. Statement

Let G_j be arbitrary finite abelian groups of odd order M_j. Let A_j be B3 sets in G_j, repetitions allowed, with m_j=|A_j| tending to infinity. Define

S_j = {a+b-c : a,b,c in A_j},   h_j=|G_j excluding S_j|.

Then h_j tends to infinity. In particular,

M_j >= (m_j^3-m_j^2+2m_j)/2 + omega(1).

Unlike the linear lower bound proved in the companion note under a zero-free Fourier hypothesis, the assertion here requires no restriction on nonprincipal Fourier zeros. No prescribed rate of divergence is asserted.

Suppose to the contrary that h_j has a bounded subsequence. Further restrict to one fixed h_j=h. Theorem A of the companion note rules out h=0, so h>=1. We use m,M,A below for terms of this subsequence, and H=G excluding S, with |H|=h.

## 2. The forced proportion of exact zeros of F

Use normalized all-character averaging E in the dual of G. Write F=hat(1_A), Q=|F|^2, W=hat(1_H), c=2m-2. The pointwise signed-fiber count in the companion note proves, for nonprincipal xi,

F(xi)(Q(xi)-c)+F(2xi)conjugate(F(xi))=-2W(xi).            (1)

Further, |S|=(m^3-m^2+2m)/2, E Q=m, E Q(xi)Q(2xi)=m^2. The identity |W|<=h and the exclusion of the principal character from doubling cycles use the fixed-hole and odd-order assumptions respectively.

The high/low estimates of the companion note do not require zero-free F. Namely let L=max_{nonprincipal}|F|. The maximizer inequality L^2<=c+L+2h/L gives L=O(sqrt(m)). On the low class Q<=m, (1) implies |F|(c-Q-L)<=2h, hence |F|=O_h(1/m), uniformly. On the high class Q>m, division by |F|>sqrt(m) in (1) gives Q=2m+O(sqrt(m)). If L=0 all nonprincipal coefficients vanish, contradicting positive nonprincipal Q-mass by (1) of the companion note; thus the maximizer division is valid.

Let f and l be the proportions of high and low frequencies among the nonprincipal characters. Since their conditional mean of Q is (Mm-m^2)/(M-1)=m+O(1/m), we have f=1/2+O(m^(-1/2)) and l=1-f. Likewise the conditional nonprincipal mean of Q(xi)Q(2xi) is (Mm^2-m^4)/(M-1)=m^2+O(m). On high-high pairs this product is 4m^2+O(m^(3/2)); on all other pairs it is O_h(1/m) or smaller. Thus the nonprincipal proportion of high-high pairs tends to 1/4. Doubling bijects the nonprincipal characters of an odd group, so the proportion of low-low pairs also tends to 1/4 by inclusion-exclusion.

Put z=Pr_nonprincipal[F=0]. Galois conjugacy under the cyclotomic automorphism sending every odd-exponent root of unity to its square gives F(xi)=0 iff F(2xi)=0. Hence every exact zero is in the low-low class and

limsup z <= 1/4.                                          (2)

For the reverse inequality, use the NONZERO pseudodeterminant. Convolution by 1_A acts on the integral augmentation lattice, and its characteristic polynomial on that lattice is monic integral and has roots exactly the nonprincipal F-values, counted with algebraic multiplicity. Dividing out the full power of the indeterminate contributed by zero eigenvalues leaves a polynomial with nonzero integer constant coefficient. Consequently

product_{nonprincipal xi with F(xi) nonzero} |F(xi)| >= 1. (3)

On high frequencies |F|=O(sqrt(m)); on nonzero low frequencies |F|=O_h(1/m). Divide the logarithm of (3) by (M-1) log m. This yields

0 <= f/2 - (l-z) + O_h(1/log m).

Since f,l tend to 1/2, liminf z>=1/4. Combining with (2),

z -> 1/4.                                                 (4)

This step only uses integrality of the nonzero eigenvalue product. It does not assert that a zero coefficient has a finite logarithm.

## 3. Zeros of W and their Q-weight

Let Z={xi: W(xi)=0}, and let w=|Z|/M. Since h>=1, the principal character is not in Z. From (1), F=0 implies W=0 on nonprincipal frequencies. On Z with F nonzero, (1) gives the exact equality |Q-c|=|F(2xi)|<=L=O(sqrt(m)). Therefore on Z outside the F-zero set,

Q/m = 2+O(m^(-1/2)).                                      (5)

It follows that

E[(Q/m)1_Z] = 2(w-z)+o(1).                               (6)

The use of z with the nonprincipal conditional normalization changes the right-hand side by O(1/M), which is absorbed in o(1). The next step uses that a set of exact zeros of a fixed-length sum of roots of unity has bounded coset complexity.

## 4. Arithmetic proof of the zero-set constraint

We include all the details behind the coset and discrepancy arguments. Write H={h_1,...,h_h}; the labels can vary with j, but h is fixed. For each character xi,

W(xi)=sum_{i=1}^h conjugate(xi(h_i)).

Partition the terms of any vanishing sum into irredundant vanishing subsums by successively taking an inclusion-minimal nonempty vanishing subset. In an irredundant block of size k, Mann's theorem on rational linear relations between roots of unity says that after division by one fixed term all the ratios are P_k-th roots of unity, where P_k is the product of the distinct primes <=k. Use P_h for all blocks. The case h=1 has no vanishing sums, and presents no exception.

There are finitely many partitions of [h]. In each block normalize the term at its smallest index to 1, and enumerate all assignments of P_h-th roots to the remaining indices for which the normalized block sums to zero. For a chosen partition and root assignment impose the equations

conjugate(xi(h_i-h_b)) = prescribed root, for i in the block with base b.

These equations either have no solution or their common solutions form one coset of the annihilator of the subgroup generated by the listed differences h_i-h_b. Conversely any solution gives W(xi)=0. Thus Z is a union of at most C_h such cosets, where C_h depends only on h, not on the group or the positions of the holes. No disjointness of the listed cosets is required.

A nonempty intersection of any finite collection of the cosets is another coset of an annihilator. Its normalized size is 1/d, where d is a positive ODD integer: d is the size of the subgroup of G annihilated by the defining characters of that coset's direction, equivalently the index of its direction in the dual group. Inclusion-exclusion expresses w as a sum of at most 2^{C_h}-1 terms that are zero or signed reciprocals of positive odd integers.

Along a subsequence, each denominator either becomes a fixed odd integer or tends to infinity; empty terms can first be stabilized as empty or nonempty. There are only boundedly many terms, so a common subsequence exists. On it w has a limit with odd denominator. In particular such a limit CANNOT equal 1/2. This is not a claim that the denominators themselves are uniformly bounded.

The same coset representation controls the WEIGHTED size. For a coset C=xi_0 K^perp, its indicator is the average over u in K of xi(u) conjugate(xi_0(u)). The all-character Fourier coefficients of Q/m at nonzero primal group elements have absolute values r_{A-A}(u)/m<=1/m, since B3 implies B2/Sidon difference uniqueness. The coefficient at u=0 is E Q/m=1. Consequently

| E[(Q/m-1) 1_C] | <= 1/m.                               (7)

This estimate is independent of the size of K, so applies to every nonempty intersection in the inclusion-exclusion formula. Summing the bounded number of terms gives

E[(Q/m)1_Z] = w+O_h(1/m).                                 (8)

Equations (4), (6), (8) imply w=2z+o(1)->1/2. This contradicts the odd-denominator subsequence conclusion. Thus there cannot exist a bounded-hole subsequence, proving the theorem.

The arithmetic ingredient above is H. B. Mann, "On linear relations between roots of unity", Mathematika 12 (1965), Theorem 1, pp.107-117, https://doi.org/10.1112/S0025579300005210 . The precise homogeneous normalized statement is also printed immediately before Lemma 1 in J.-H. Evertse, "The number of solutions of linear equations in roots of unity", author-hosted paper https://www.math.leidenuniv.nl/~evertsejh/98-roots.pdf . No estimates for the number of possible assignments are needed beyond finiteness at each fixed h.

## 5. Independent compact-group proof of the fixed-complexity step

This alternative replaces Mann's theorem and Section 4; Sections 2-3 remain unchanged. It also explains the role of odd order geometrically.

Let K_j be the image of the dual group in the h-torus under

xi -> (conjugate(xi(h_1)),...,conjugate(xi(h_h))).

After taking a subsequence the finite subgroups K_j converge in Hausdorff distance to a closed subgroup K of the compact torus. Products and inverses are continuous, so the limit is a subgroup. Its annihilator is a subgroup of Z^h and is finitely generated. For every character in a generating list of this annihilator, its image on K_j is, for large j, a subgroup of the circle contained in a sufficiently small arc around 1. Such a subgroup is trivial. Hence eventually K_j is contained in K, using the usual annihilator characterization of a closed subgroup of a torus.

The closed subgroup K is a compact abelian Lie group; its identity component K^0 is a torus and its component group is finite. The projections of K_j to K/K^0 must equal this finite group for large j by Hausdorff convergence. Every K_j has odd order, being an image of the dual of an odd-order group. It follows that d=|K/K^0| is odd.

Uniform probability on K_j converges weakly to Haar measure on K. One proof tests ambient characters: characters trivial on K are eventually trivial on K_j; each character nontrivial on K is eventually nontrivial on K_j by Hausdorff convergence, and has integral zero there. Trigonometric polynomials are dense in continuous functions.

The same weak limit holds for the nonnegative measure obtained by weighting characters by Q/m before pushing them into the h-torus. In fact these are probability measures; for each ambient integer character n, its pullback has the form xi -> xi(u_j) for an integer combination u_j of the h_j-labels. If u_j=0 the weighted and unweighted test integrals both equal 1; otherwise the unweighted integral is zero and the weighted integral has absolute value <=1/m by Sidon difference uniqueness. Trigonometric polynomial approximation proves the claim.

Now P(z)=z_1+...+z_h is real analytic on each component of K. On any given connected torus component its zero set has Haar measure zero unless it vanishes identically; this follows from the zero-measure theorem for a nonzero real analytic function, applied to |P|^2, and includes singleton components. Say P vanishes identically on r components. Since eventually K_j is contained in K, if U is the union of those components then U intersect K_j is contained in the zero set on K_j. Its indicator is continuous on K (or extend its value to a continuous function on the ambient torus), and its limiting weighted and unweighted mass is r/d. The whole zero set in K is closed, with limiting Haar mass also r/d; the closed-set half of the Portmanteau theorem gives the corresponding upper bound for both measures. Consequently w and E[(Q/m)1_Z] both tend to r/d. Equations (4) and (6) now give r/d=1/2, inconsistent with odd d.

This second proof uses only the stated compact-group and analytic facts and no root-of-unity pattern enumeration. The finite arithmetic proof in Section 4 gives a separate direct verification.

## 6. Interpretation

For a hypothetical odd-group sequence with boundedly many holes, the near-perfect Fourier equation and an integral pseudodeterminant force exactly one quarter of the nonprincipal amplitudes to vanish asymptotically. Zeros of the hole transform would then have to occupy asymptotically one half of the dual. A fixed number of holes cannot produce that limiting zero fraction in odd groups: the relevant cosets have odd index and bounded complexity. This is the contradiction.

The theorem gives h->infinity, not h comparable to m or to M. The companion note gives a stronger linear statement when the arithmetic norm can be applied to a fully zero-free nonprincipal spectrum. Neither result provides the still-missing positive saving in the doubly weighted mixed energies, and neither solves the interval root theorem.

# A polynomial bound for unit circles in a common finite-rank chord spectrum

Identify the Euclidean plane with the complex numbers. Let Γ be any multiplicative subgroup of the unit circle of rank at most r (torsion is allowed), and put

    D_Γ = {2 − g − g⁻¹ : g∈Γ} ⊂ [0,4].

Call a pair of distinct sites admissible if its squared distance belongs to D_Γ. For any set P of n points, the number of distinct unit circles having three pairwise admissible contacts in P is O(exp(C(r+1)) n^(7/4)) for an absolute constant C. The group is common, but the three directions on each counted circle may lie in an arbitrary coset of Γ, different for every circle. Indeed for unit directions u,v the squared chord length is 2−u/v−v/u. Conversely equality with 2−g−g⁻¹ implies u/v∈{g,g⁻¹}.

In particular, all rich unit circles of an arbitrary finite subset of the Gaussian localization Z[i,1/S] satisfy this bound if the number of split rational primes in S is at most r. No coordinate height or denominator exponent bound and no hypothesis on the circle centers is required. The estimate is subquadratic uniformly for r=o(log n), and also for r≤c log n with a sufficiently small absolute c. This does not bound the count for all real configurations, where no common low-rank chord spectrum is assumed.

## Finite families of multiplicative parameter sets

The following application of the Evertse–Schlickewei–Schmidt unit-equation theorem will be used with four variables. Suppose a bounded list of Laurent polynomials, with complex coefficients and exponent vectors in a fixed finite subset of Z⁴, must vanish at g∈Γ⁴. Their solutions are covered by at most Q_r=C₀ exp(C₁r) translates of connected algebraic subtori of (C*)⁴ on each of which all the polynomials vanish identically. The constants depend only on the bound on the list and the finite support. Each retained translate has a representative in Γ⁴; a translate missing all the given solutions is discarded.

To verify this statement, combine equal monomials of each Laurent polynomial and delete zero coefficients. Ignore zero polynomials. A one-term nonzero polynomial cannot vanish. At each solution partition the terms of each vanishing polynomial into inclusion-minimal zero subsums. The number of partition choices is bounded in terms of the support alone. In each block divide by a reference term: the remaining monomial ratios, before multiplication by their coefficient ratios, form an element of a multiplicative group of rank at most 4r, being the image of Γ⁴ under a tuple of characters. There is no vanishing subsum among those normalized terms. A two-term block fixes one ratio directly. For a block of b≥3 terms, Theorem 1.1 of Evertse–Schlickewei–Schmidt bounds the number of possible (b−1)-tuples by exp((6(b−1))^(3(b−1))(4r+1)), independently of all coefficient values. Multiplying these finitely many bounds still gives C₀ exp(C₁r).

Each complete choice imposes finitely many equations g^a=λ. A nonempty such set is a coset of the common kernel of the corresponding characters; throughout it the original block sums vanish. Smith normal form splits the kernel into finitely many translates of a connected torus. The index of its character lattice in its saturation is uniformly bounded because the exponent differences come from a fixed finite list. Empty intersections and components with no actual solution may be discarded. On a connected translate through an actual tuple γ⁰, write the coordinates as γ_i⁰ times Laurent monomials in independent parameters t₁,...,t_d. The usual torus isomorphism has a monomial inverse on the subtorus; in particular actual tuples of unit modulus correspond to parameters of unit modulus. Dimension-zero components are single points.

## Four-anchor common-neighbor lemma

Fix four distinct arbitrary anchors in the plane. Except for at most Q'_r points, every point at admissible distance from all four lies on an anchor-determined unit circle S such that each anchor is on S or is its center. There are at most four candidate circles: at least three of the four distinct anchors must be on any such S, and three distinct sites determine at most one circle. The error bound Q'_r is C₂ exp(C₃r), uniform in all anchors, and may be increased to at least one.

First suppose three of the anchors are noncollinear. Write p_i for the anchors, g_i for the four chosen elements of Γ, and m_i=2−g_i−g_i⁻¹ for the four squared distances. Subtracting squared-distance equations for the three noncollinear anchors gives an invertible real two-by-two system for the coordinates of the neighbor. Therefore its two coordinates x,y are real affine linear functions of m₁,m₂,m₃. Denote their Laurent expressions x(g),y(g) and set Z=x+iy, W=x−iy. Impose the four Laurent equations

    (Z−p_i)(W−conj(p_i))=2−g_i−g_i⁻¹.

Their number and exponent support are uniformly bounded: each of x,y is a linear combination of 1 and univariate powers g_j^(±1), and only pairwise products are taken. The four-anchor shape can influence the coefficients without changing the preceding unit-equation bound. Every actual common neighbor is represented. On the compact real torus of any retained component, m_i,x,y are real and W is the complex conjugate of Z. A point component or a component on which Z is constant contributes at most one neighbor.

Consider a component on which Z is nonconstant. In its monomial coordinates restrict to t_j=t^(v_j) for integers v_j chosen to distinguish all characters in the finite Laurent support of Z (including the zero character) and to preserve nonconstancy of any nonconstant g_i. Such v avoids a finite union of proper integer hyperplanes. Write Z₀ for the constant coefficient of Z. It is unchanged by this restriction. On |t|=1 the resulting one-variable Laurent polynomial obeys

    |Z(t)−p_i|² = |1−a_i t^(k_i)|²,    |a_i|=1,   k_i∈Z.

For k_i=0 the right side is constant. A nonzero Laurent polynomial of constant modulus on the circle is a single monomial, since f(t)conj(f(1/conj(t))) is a nonzero constant Laurent polynomial and the Laurent units are precisely constant multiples of monomials. If this constant is zero, Z would be constant. For k_i≠0 the Laurent polynomial f=Z−p_i must be a unit-modulus multiple of a monomial times (1−a_i t^(k_i)). To see this, the Laurent identity for f times its conjugate-reciprocal holds over C* by equality on the unit circle. All its nonzero roots are simple roots of 1−a_i t^(k_i), each with multiplicity two in the product. They lie on the unit circle. Conjugate reciprocity preserves the order of any root there, so each occurs exactly once in f; there are no other roots in C*. The quotient is a Laurent unit, of modulus one on the circle. Negative k_i can also be replaced by −k_i and conjugating a_i, which leaves the squared modulus unchanged.

Choose an anchor p_i≠Z₀, possible because the anchors are distinct. The constant coefficient of Z−p_i is nonzero. Since Z is nonconstant, the one-monomial case is impossible. The two-monomial formula forces exactly one nonconstant Laurent term of Z and its coefficient has modulus one. Because the chosen restriction preserved distinct characters, on the whole component Z=Z₀+βχ for a nontrivial character χ and |β|=1. Its actual values thus lie on the unit circle centered at Z₀. For every other anchor p_j≠Z₀ the same constant-coefficient argument shows |Z₀−p_j|=1. Anchors equal to the center are allowed. This proves the claim in the noncollinear case without treating singleton components as curves.

If the four anchors are collinear, rotate and translate to put their four distinct real coordinates at s₁,...,s₄ on the horizontal axis. For every choice of three indices, choose real coefficients b_i, all nonzero, with Σb_i=Σb_i s_i=0. The Vandermonde determinant gives Σb_i s_i²≠0. Every common neighbor satisfies

    Σ b_i m_i = Σ b_i s_i²

on that triple. These are four Laurent equations of bounded support. On a retained torus translate, m_i=2−a_iχ_i−a_i⁻¹χ_i⁻¹, with |a_i|=1. If all three characters for one triple were nonconstant, the constant coefficient of the left side would be 2Σb_i=0, regardless of possible cancellation of nonconstant characters; the right side is nonzero. Thus every three indices include a constant coordinate character. There are at least two constant m_i among the four indices. Each retained component provides at most two real common neighbors, by intersecting the two fixed-distance circles around the corresponding distinct anchors (zero distances cause no problem). This gives the uniform error bound in the collinear case, with no candidate circle needed.

## Counting qualifying circles

Let G be the simple graph of admissible pairs among P. Put Q=Q'_r. Call a unit circle heavy if it contains at least t=ceil(3√n) sites of P. The finitely many heavy circles number h=O(n/t), and their summed occupancies are O(n). For the first fact choose exactly t sites on each heavy circle. Writing d_x for their incidence degrees, Cauchy–Schwarz gives (ht)²≤n Σd_x²≤n(ht+2h(h−1)), because each pair of circles intersects at at most two sites. This yields h(t²−2n)≤nt. For the full heavy incidences, Σ_x d_x≤n+Σ_x binom(d_x,2)≤n+2 binom(h,2)=O(n), now with d_x the full degrees. If t>n there are no heavy circles.

For a fixed heavy circle S with s sites, any four anchors on S have at most Q common neighbors outside S. In fact any candidate circle from the four-anchor lemma would contain at least three of these sites and hence would have to equal S. In the bipartite graph of admissible edges from S to the outside, summing binom(deg(y),4) over outside vertices y gives at most Q binom(s,4). Using d≤3+24^(1/4)binom(d,4)^(1/4) for integers d≥0 and Hölder gives

    e(S,P outside S) ≤ 3n + O(Q^(1/4) n^(3/4) s).

Summing over the heavy circles gives O(n^(3/2)+Q^(1/4)n^(7/4)) cross pairs, counted with multiplicity. For each qualifying rich circle choose a triple of pairwise admissible sites. If it touches a heavy circle in a chosen site then either the counted circle is itself that heavy circle or two of its chosen sites form such a cross pair. A fixed pair lies on at most two unit circles. The count of circles with selected triples touching heavy vertices is therefore bounded by twice this cross-pair sum plus h.

Delete all sites on heavy circles. The remaining set P' has no unit circle with t sites. Let d_v be its admissible graph degrees and let s(S)=|P'∩S|. Summing the common-neighbor bound over all four-anchor subsets gives

    Σ_v binom(d_v,4) ≤ Q binom(n,4) + Σ_(S:s(S)≥3) s(S) binom(s(S)+1,4).

Indeed every nonexceptional neighbor is on a candidate unit circle S, and all its four anchors belong to the s(S) sites on S plus possibly its center. There are finitely many circles in this sum; the sum of s(S)(s(S)−1) is at most 2n(n−1) because each ordered pair lies on at most two unit circles. Thus Σ s(S)²=O(n²). Since every s(S)<t, the last sum is O(t³ n²)=O(n^(7/2)). Applying the same degree inequality and Hölder yields O(Q^(1/4)n^(7/4)+n^(13/8)+n) admissible edges on P'. Every remaining selected qualifying circle uses such a pair and each pair supports at most two unit circles. Together with the heavy-circle bound this proves the theorem, with an absolute exponent constant in exp(C(r+1)). No triangle removal theorem is needed for this estimate.

## Gaussian localization independent of all heights

For a circle through three rational-coordinate sites its center c has rational coordinates by solving the two perpendicular-bisector equations. For two distinct Gaussian S-integral contacts put u=p−c, v=q−c, g=u/v. Then g∈Q(i), |g|=1 and g+g⁻¹=2−|p−q|² is in Z[1/S]. Both g and g⁻¹ solve the resulting monic quadratic over Z[1/S], so are integral there; the integral closure in Q(i) is Z[i,1/S]. Thus g is a norm-one unit of this Gaussian localization, even if c itself does not belong to it. By unique factorization these units have rank at most the number of inverted split primes: their valuations are opposite at conjugate primes, vanish at inert and ramified primes, and the remaining Gaussian unit ambiguity is finite. The preceding result applies to all the rich unit circles of P.

Evertse, Schlickewei and Schmidt, “Linear equations in variables which lie in a multiplicative group,” Theorem 1.1, Annals of Mathematics 155 (2002), 807–836. https://doi.org/10.2307/3062133

# Actual cross palettes of sparse sums from a high-degree norm-one orbit

Status: ordinary proof and exact finite diagnostics; not Lean-verified, not an upstream submission, and no novelty claim. This note tests a concrete fixed-radius, fixed-denominator CM construction outside the fixed-field asymptotic regime. It counts actual distances. It does not cover arbitrary rich norm-one shells in class-field towers.

## 1. The candidate and two conclusions

Let epsilon be a complex number with |epsilon|=1. Put tau=epsilon+epsilon^{-1}, and assume its algebraic degree over Q is at least L. More generally it suffices that
\[
 1,\ \epsilon+\epsilon^{-1},\ldots,
 \epsilon^{L-1}+\epsilon^{-(L-1)}
 \tag{1}
\]
are linearly independent over Q.

For k>=1, let
\[
 \mathcal P_{L,k}
  =\{P\in\mathbb Z_{\ge0}[X]:\deg P<L,\ P(1)=k\},
 \qquad
 \Sigma_{L,k}=\{P(\epsilon):P\in\mathcal P_{L,k}\}.
\]
Thus Sigma is the complete k-fold additive sumset of the norm-one shell
U={1,epsilon,...,epsilon^{L-1}}, with repetitions permitted.

There are
\[
 n=\binom{L+k-1}{k}
 \tag{2}
\]
points in Sigma, and Sigma and -Sigma are disjoint. The following actual-palette bounds hold:

**Complete sumsets, any k.**
\[
 |\Delta(\Sigma_{L,k},-\Sigma_{L,k})|\ge n.
 \tag{3}
\]
In fact the squared distances from the actual pin -k in -Sigma are all distinct.

**Arbitrary sparse selections, fixed k.** For any nonempty
A subset Sigma_{L,k} and C subset Sigma_{L,k}, with B=-C,
\[
 |\Delta(A,B)|
 \ge\frac{\max(|A|,|B|)}{k\,2^{2k-1}}.
 \tag{4}
\]
No marker point is added. Every pin used belongs to the selected opposite set. This rules out an o(n/sqrt(log n)) construction from any balanced selections in this family when k is fixed, even if the field and L vary.

For complete sumsets with k fixed, a stronger estimate is available:
\[
 |\Delta(\Sigma_{L,k},-\Sigma_{L,k})|
 \ge\frac{\binom L{2k}}{L\,2^{2k-2}}
 =\Omega_k(n^{\,2-1/k})
 \quad (L\ge2k).
 \tag{5}
\]
For k>=2 this is superlinear in n as L tends to infinity.

The constant in (4) depends exponentially on k, so arbitrary sparse selections with k growing are not excluded by (4). Complete sumsets are excluded for every k by (3).

## 2. Why a single distance determines an exact autocorrelation

The traces
tau_j=epsilon^j+epsilon^{-j} are monic integer polynomials of degree j in tau for j>=1, by
tau_0=2, tau_1=tau, tau_{j+1}=tau tau_j-tau_{j-1}.
Thus the stated degree condition implies (1).

For a nonnegative-coefficient polynomial
R(X)=sum_{i=0}^{L-1} r_i X^i,
\[
 |R(\epsilon)|^2
 =\sum_i r_i^2+
   \sum_{h=1}^{L-1}
      \left(\sum_{i=0}^{L-1-h}r_i r_{i+h}\right)\tau_h.
 \tag{6}
\]
Consequently equal squared absolute values imply equality of every coefficient on the right, equivalently
\[
 R(X)R(X^{-1})=S(X)S(X^{-1})
 \tag{7}
\]
as Laurent polynomials over Q.

If R(1)=m is known, these coefficients determine the complete multiset of pairwise distances among m exponent tokens, with r_i tokens at position i:

* distance h>0 occurs sum_i r_i r_{i+h} times;
* distance zero occurs (sum_i r_i^2-m)/2 times.

Repeated summands are fully accounted for. There is no numerical approximation and no assumption that the norm value is rational.

The evaluation map P->P(epsilon) is injective for degree<P bound L, since [Q(epsilon):Q]>= [Q(tau):Q]>=L. Also P(epsilon)=-Q(epsilon) would give the nonzero polynomial P+Q of degree<L vanishing at epsilon. This proves (2), and proves disjointness without needing a short-arc assumption.

## 3. Complete sumsets: the actual endpoint pin is injective

The point k belongs to Sigma, so -k is an actual point of -Sigma. A squared distance from it has the form
\[
 |k+P(\epsilon)|^2.
\]
Set R(X)=k+P(X). The polynomial R has real coefficients, positive constant, and no zero in the open unit disk. Indeed, if P is nonconstant and |z|<1,
\[
 |P(z)|\le P(0)+\sum_{i>0}p_i|z|^i<P(1)=k,
\]
so k+P(z) cannot vanish. If P is constant the assertion is immediate.

Here is the elementary uniqueness statement used. If real polynomials R,S have positive constants, have no zeros inside the unit disk, and satisfy (7), then R=S:

1. Their degrees agree, because the largest exponent in R(X)R(X^{-1}) is deg R with nonzero coefficient R(0) times the leading coefficient.
2. Every root outside the unit circle occurs in R and S with the same multiplicity: their reciprocal arguments are inside the disk and cannot be roots.
3. At a unit-circle root alpha, real coefficients give equal multiplicities at alpha and conjugate(alpha)=alpha^{-1}. Thus its multiplicity in the Laurent product is twice its multiplicity in R, and similarly in S.
4. All roots therefore agree with multiplicity. The polynomials differ by a positive scalar, and (7) forces that scalar to be 1.

Apply this to k+P and k+Q after (6). Equal distances from -k force P=Q. This proves (3) uniformly in k and L.

This is the familiar positive minimum-phase factor uniqueness written out directly; no external factorization theorem is needed. The pin is naturally present in the full additive sumset, rather than appended to the configuration.

## 4. Sparse selections: bounded turnpike ambiguity, including repetitions

We use an elementary reconstruction lemma.

**Lemma.** A multiset of m>=2 real points is determined by its multiset of pairwise distances, including zeros, up to translation in at most 2^{m-2} ways.

**Proof.** Let D be the largest distance, translate the minimum to 0, and place one copy of each endpoint 0,D. If D=0 the multiset is uniquely determined. Otherwise, retain the multiset of pair distances not yet accounted for between placed tokens.

For a valid completion let u and v be the smallest and largest unplaced positions. The largest remaining distance is
d=max(v,D-u): it occurs from an unplaced point to an endpoint, and every distance involving unplaced points is at most this maximum. Hence the next token can be chosen at either d or D-d. Remove its distances to every already placed token, with multiplicities. An invalid branch is discarded.

There are at most two branches at each of the remaining m-2 token placements. Endpoints and interior positions may repeat; zero distances are retained and the same argument applies. Every valid completion has a branch in this reconstruction tree. This proves the bound.

Now fix any actual b=-Q(epsilon) in B, where Q(1)=k. For each a=P(epsilon) in A, the cross difference is (P+Q)(epsilon), whose exponent multiset has m=2k tokens. By (6), a squared distance determines its pair-distance multiset.

By the lemma there are at most 2^{2k-2} normalized exponent multisets up to translation. Choose one exponent q_0 occurring in the fixed Q. A translated candidate multiset P+Q must contain q_0. For each normalized candidate, there are at most 2k translations which place one of its tokens at q_0. Once P+Q is specified, subtract the fixed Q to obtain P uniquely, or reject it if any coefficient becomes negative.

Thus each actual pinned-circle fiber contains at most
\[
 2k\,2^{2k-2}=k\,2^{2k-1}
 \tag{8}
\]
points of A. This proves the |A| version of (4). Interchanging A and C gives the maximum. No pin outside the selected configuration occurs anywhere in the argument.

More generally, k summands on one side and ell on the other give the constant
(k+ell)2^{k+ell-2}; balanced equal-k sets are the case of interest.

## 5. Complete palette growth from distinct exponent supports

For every 2k-element subset S of {0,...,L-1}, partition S into two k-element sets. Their corresponding sums belong to Sigma, so
\[
 \left|\sum_{s\in S}\epsilon^s\right|^2
\]
occurs in the cross palette of Sigma and -Sigma.

A fixed such value determines the full pair-distance multiset of S by (6). Up to translation it comes from at most 2^{2k-2} supports, and each normalized support has at most L placements in {0,...,L-1}. Therefore a palette value accounts for at most L2^{2k-2} of the binomial(L,2k) supports. This proves (5).

The complete cross palette is exactly the norm image of the full 2k-fold sumset, since every exponent multiset of mass2k can be partitioned into two multisets of massk. This identity is what the diagnostic enumerates.

## 6. Exact high-degree CM realization with denominator 5

The abstract hypothesis is realized in a concrete degree-growing family. Put
\[
 \eta=\frac{3+4i}{5}=\frac{2+i}{2-i},\qquad
 \epsilon_N=\exp(i\,\arg(\eta)/N),\qquad
 K_N=\mathbb Q(\epsilon_N).
\]
At the Gaussian prime pi=2+i, the pi-adic valuation of eta is 1. Hence X^N-eta is Eisenstein over the DVR Z[i]_(pi), so it is irreducible over Q(i). Also
\[
 i=\frac{5\epsilon_N^N-3}{4}\in K_N.
\]
Therefore [K_N:Q]=2N.

Let F_N=Q(epsilon_N+epsilon_N^{-1}). Since epsilon_N is nonreal and quadratic over F_N,
\[
 [F_N:Q]=N.
\]
Every conjugate of epsilon_N is a root of eta or conjugate(eta), so every conjugate has modulus1. Thus every conjugate of its trace is real: F_N is totally real, K_N is totally imaginary, and K_N/F_N is quadratic CM. In particular the trace degree is exactly N, and all preceding conclusions apply for L<=N.

For 0<=j<=N,
\[
 (5\epsilon_N^j)^N=5^{N-j}(3+4i)^j\in\mathbb Z[i].
\]
Thus 5epsilon_N^j is integral, and all k-fold sums used above lie in 5^{-1}O_{K_N}. Every complex conjugate of such a sum has magnitude at most k.

For fixed k and L=N tending to infinity, this gives n~N^k/k! points per color inside a product disk of the fixed radius k, with the fixed denominator5, in CM fields of growing degree. It is precisely a preasymptotic, degree-varying candidate. Bounds (3)--(5) eliminate the complete-sum and fixed-k sparse-selection versions directly, without using genus saturation or a field-uniform norm asymptotic.

No bounded-root-discriminant assertion is made for K_N. Its shell has N elements, whereas the much richer norm-one shells from class-field towers can be exponential in the field degree. This calculation does not automatically apply to those shells: its essential input is independence of all needed trace frequencies.

## 7. Exact finite diagnostic and receipt

Source blob:
81fd8253b4642c0a06888b2bb144badb25afacd4

Receipt blob:
c2242230153011d68572f33a85c094ddb2156c1a

Suggested paths:
audit/sparse-shell-autocorrelation-diagnostic.js
audit/sparse-shell-autocorrelation-diagnostic.json

The source enumerates all multisets of mass2k from L exponent positions, forms the exact integer autocorrelation signature (6), and counts distinct signatures. It also enumerates the actual pinned palette at -k. Every enumerated multiset count is checked against its binomial cardinality. Complex floating point distances are never used; reported ratios are merely summaries.

Selected exact results:

| L | k | Points in each color | Complete cross palette | Palette / points |
|---:|---:|---:|---:|---:|
| 8 | 2 | 36 | 70 | 1.9444... |
| 16 | 2 | 136 | 444 | 3.2647... |
| 32 | 2 | 528 | 3128 | 5.9242... |
| 8 | 3 | 120 | 416 | 3.4666... |
| 16 | 3 | 816 | 7868 | 9.6421... |
| 8 | 4 | 330 | 1750 | 5.3030... |
| 12 | 4 | 1365 | 16029 | 11.7428... |

Every tested pinned palette at -k had one value for every point, as (3) proves. The finite diagnostic is separate from the ordinary proof and supplies no evidence for an untested asymptotic construction.

## 8. What this test changes

Adding or sparsely selecting a fixed number of terms from this high-degree norm-one orbit does not spread one heavy norm fiber into a uniformly compressed cross palette. The actual pinned distances already prevent it. For the complete sumsets, the full palette grows even faster when the summand count is fixed.

The remaining seams include sparse selections with the number of summands growing, shells whose trace relations occur within the required frequency range, and non-orbit rich norm-one sets. They require a different complete-palette calculation. The result here does not replace that missing construction analysis with a volume bound.

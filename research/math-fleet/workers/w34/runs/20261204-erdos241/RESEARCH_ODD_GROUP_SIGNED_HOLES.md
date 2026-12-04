# Holes in the signed triple image of an odd-group B3 set

Worker: w34 / Erdos241.erdos_241. Date: 2026-12-04.
Status: written proofs of two finite-group refinements. The Fourier, cyclotomic and counting arguments below are not represented here as Lean-verified. They do not establish any improved leading density coefficient, do not imply the interval asymptotic, and carry no novelty claim.

## Statements

Let G be a finite abelian group of odd order M, let A be a B3 subset of G with m=|A|>=2, and put

S = {a+b-c : a,b,c in A},  H = G excluding S,  h = |H|.

All three positions can repeat in the B3 definition. The exact signed-image size and corresponding hole identity are

|S| = m(m^2-m+2)/2,    M = m(m^2-m+2)/2 + h.             (1)

Theorem A (odd groups). One always has h>=1.

Theorem B (zero-free Fourier spectrum). Take any sequence of such sets with m tending to infinity. Suppose that the Fourier transform of 1_A has no zero at any nonprincipal character of G. Then

liminf h/m >= 1/2.                                        (2)

The zero-free condition is automatic for a nonempty proper subset of a cyclic group of prime order. In particular (2) holds for B3 sets in odd prime cyclic groups. The zero-free condition is not automatic in general odd groups, and is not imposed in Theorem A.

Both improvements are subleading relative to the elementary ambient scale m^3/2.

## 1. The pointwise identity

Use unnormalized convolution on G, write a=1_A, tilde(a)(x)=a(-x), and

g = a*a*tilde(a),   j = 1_{2.A}*tilde(a),   c = 2m-2.

Here 2.A={2a:a in A} is the dilated set. The map (u,v) -> 2u-v is injective: equality of two such values gives equality of the B3 triples (u,u,s) and (r,r,v), forcing u=r by multiplicity, then v=s. The image indicator is therefore j. This image includes A by taking u=v.

If x in A, the g-fiber has 2m-1 ordered representations (the negative label cancels one of the positive labels). For x outside A, B3 makes the negative label and the unordered positive pair unique when a representation exists; hence g is 1 for a repeated positive pair and 2 for distinct positives. This gives

g = 2*1_G - 2*1_H - j + c*a.                              (3)

For completeness, outside A the number of unordered signed triples equals m times the number of two-element multisets on m-1 labels: choose the negative label v, then the positive multiset from A excluding v. This is m^2(m-1)/2. Adjoining A establishes (1).

Use F(xi)=sum_{a in A} conjugate(xi(a)), Q=|F|^2, B(xi)=F(2xi)conjugate(F(xi)), and W(xi)=hat(1_H)(xi). On nonprincipal characters (3) yields the exact error identity

F(xi)(Q(xi)-c) + F(2xi)conjugate(F(xi)) = -2 W(xi).       (4)

Averages over all characters below have factor 1/M. We use

average Q = m,
average Q(xi) Q(2xi) = m^2.                                (5)

The second equality counts a-b=2(u-v). The B3 triples (a,v,v), (b,u,u) force u=v, a=b. This is precisely the disjointness of nonzero ordinary differences and doubled differences.

## 2. Exact odd-group exclusion

Suppose H is empty. On a nonprincipal character with F(xi) nonzero, take absolute values in (4) and cancel |F(xi)|. This gives

Q(2xi) = (Q(xi)-c)^2.                                    (6)

Because G has odd exponent e, the automorphism zeta_e -> zeta_e^2 of the cyclotomic field carries F(xi) to F(2xi). Therefore F(xi) is nonzero if and only if F(2xi) is nonzero. Doubling also maps nonprincipal characters to nonprincipal characters.

For m>2, no positive nonprincipal value x=Q(xi) can satisfy x<=m-2. For then (6) gives y=Q(2xi)>=(c-(m-2))^2=m^2. The trivial bound Q<=m^2 forces y=m^2>0. A second use of (6) gives

Q(4xi) = (m^2-2m+2)^2 > m^2,

since m^2-3m+2=(m-1)(m-2)>0, contradiction.

Thus for any nonprincipal xi with Q(xi)>0, also Q(2xi)>m-2. The total nonprincipal Q-weight is positive because average Q - Q(0)/M=m-m^2/M>0 by (1) and m>=2. However, by subtracting the principal character from (5), the exact Q-weighted mean of Q(2xi) over nonprincipal characters is

(m^2-m^4/M)/(m-m^2/M) = m-2,                              (7)

where the last equality uses M=m(m^2-m+2)/2 under H empty. This contradicts the strict pointwise bound on the support of the weights. If m=2, exact coverage would require M=4, which is not odd. Theorem A follows.

An alternative bound not needed above is that (6) forces Q on every nonzero doubling cycle into [c-alpha,c+alpha], where alpha=(1+sqrt(8m-7))/2 and alpha^2=c+alpha. Indeed above c+alpha the real quadratic map q -> (q-c)^2 grows strictly. The shorter two-step argument proves exactly what (7) requires.

## 3. Product constraint in the zero-free case

For a prime cyclic group of order p and a nonempty proper A, write P_A(z)=sum_{a in A} z^a using representatives 0,...,p-1. If P_A vanished at any nontrivial p-th root of unity, Phi_p=1+z+...+z^{p-1} would divide P_A. Since deg(P_A)<=p-1 and its coefficients are 0 or 1, this would force A to be empty or full. Thus every nonprincipal F is nonzero, and the product of all nonprincipal F is the nonzero integer cyclotomic norm of P_A(zeta_p).

More generally, for any finite abelian group with no nonprincipal Fourier zeros, the product of the nonprincipal F is a nonzero integer. Convolution by a preserves the integral augmentation lattice

{v in Z^G : sum_{x in G} v(x)=0}.

The determinant in any integral basis of this free rank-(M-1) lattice is an integer. Over the complex numbers, characters diagonalize this restriction with eigenvalues the nonprincipal F (up to permutation/conjugation from the choice of convention). Hence the absolute determinant is the relevant positive integer.

Write E_# for conditional uniform expectation over the M-1 nonprincipal characters. The product bound is exactly

exp(E_# log |F|) >= 1.                                    (8)

This is an arithmetic restriction, not a consequence of the truncated nonnegative moment Gram matrices alone.

## 4. Quantitative hole lower bound

To prove (2) it suffices to consider a subsequence h<=C m for a fixed C: otherwise the claimed liminf bound is automatic. By (1), M=m^3/2+O(m^2). By Theorem A, h>=1.

Let L=max_{xi nonprincipal}|F(xi)|. At a maximizer, the triangle inequality in (4) and |W|<=h give

L^2 <= c+L+2h/L.

If L<=sqrt(m) there is nothing to show; if L>sqrt(m), the last term is O(sqrt(m)). Solving the resulting quadratic bound gives L=O(sqrt(m)), uniformly along this subsequence. All implicit constants in this section may depend on C, but not on m.

Call a nonprincipal frequency low if Q<=m and high otherwise. On the low frequencies, (4) gives

|F|(c-Q-L) <= 2|W|.

Initially c-Q-L>=m-O(sqrt(m)), so |F|=O(1) by |W|<=h=O(m). Feeding Q=O(1) back into the same inequality yields the stronger uniform bound

|F| <= (1+O(m^(-1/2))) |W|/m        on low frequencies.    (9)

On high frequencies, dividing (4) by |F|>sqrt(m) gives

|Q-c| <= L+2h/sqrt(m) = O(sqrt(m)),

so

Q = 2m+O(sqrt(m))        on high frequencies.              (10)

Let f and l=1-f be the high and low proportions among the nonprincipal characters. Since

E_# Q = (Mm-m^2)/(M-1) = m+O(1/m),

the low estimate Q=O(1) and the uniform high estimate (10) give

f = 1/2+O(m^(-1/2)),  l = 1/2+O(m^(-1/2)).                (11)

In particular both classes are nonempty for large m.

A useful second count improves the constant in the final bound. The mixed additive energy

E(A,H) = M^(-1) sum_xi Q(xi)|W(xi)|^2

counts ordered a+h1=b+h2. Its diagonal a=b, h1=h2 contributes mh, so E(A,H)>=mh. The principal term is m^2 h^2/M = O(h) because h=O(m). The low nonprincipal contribution is O(h) by Q=O(1) there and Parseval M^(-1)sum |W|^2=h. By (10), the high contribution is at most (2m+O(sqrt(m))) times its corresponding Parseval mass. It follows that

M^(-1) sum_high |W|^2 >= (1/2-O(m^(-1/2))) h,
M^(-1) sum_low  |W|^2 <= (1/2+O(m^(-1/2))) h.             (12)

The factor between normalization by M and by M-1 is 1+O(1/M). Combining (11)-(12), the conditional root mean square of |W| on the low class is at most (1+O(m^(-1/2)))sqrt(h). The geometric mean is no larger. Equation (9) therefore gives the conditional geometric-mean bound

GM_low |F| <= (1+O(m^(-1/2))) sqrt(h)/m.                 (13)

On the high class, (10) gives

GM_high |F| <= (1+O(m^(-1/2))) sqrt(2m).                 (14)

There are no logarithms of zero in (8), (13), (14); if W vanished on a low frequency, (9) would force F=0 there, which is excluded by the hypothesis.

Finally (8), (11), (13) and (14) imply

1 <= [(1+O(m^(-1/2))) sqrt(2m)]^f
     [(1+O(m^(-1/2))) sqrt(h)/m]^l
  = (2h/m)^(1/4) (1+o(1)).                               (15)

For the last step, 1<=h<=Cm ensures all logarithms of the displayed factors are O(log m). Changing f,l to 1/2 costs O((log m)/sqrt(m)) in the logarithm, which tends to zero. Rearranging proves (2).

A rougher use of total Parseval mass without the independent lower bound E(A,H)>=mh would give only 1/4 in place of 1/2. Equation (12) is the step that supports the stronger coefficient.

## 5. Scope and unresolved issues

The exact error identity (4) is valid whether or not the signed image is perfect. What fails in current work at positive hole density is control of the Fourier error W relative to the two principal amplitude scales. Ordinary moment convergence alone does not force a nonzero algebraic integer Fourier coefficient to vanish. We also do not know how to replace the zero-free condition in Theorem B for arbitrary odd groups: exact zeros contribute no arithmetic-norm lower bound.

A positive fraction of M holes, rather than the linear-in-m lower bound here, would be needed for a fixed improvement of the leading group coefficient. Even a leading finite-group improvement would require a separate argument to transfer to the integer interval problem, as explained in RESEARCH_TWO_FREQUENCY_GRAM.md.

The odd-order scope of Theorem A matters. For a directly checked counterexample see A={(0,0),(1,1),(0,5)} in Z/2 x Z/6 in the primary paper at https://arxiv.org/pdf/1612.08837, Example 1 in the section on constructions based on B_h sets. That B3 set has m=3 and |S|=12=|G|, so a blanket exclusion in all finite abelian groups is false.

For context on the B_h/lattice-packing correspondence see https://arxiv.org/abs/1409.5276 and https://arxiv.org/abs/1610.01341. These citations are background; no claim of priority or literature-wide novelty is made here. The root Erdos241 coefficient-one asymptotic remains open.

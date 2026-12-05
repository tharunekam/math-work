# All lifts of ground exponents of binary weight two in even half-degree

Let m≥4 be even, q=2^m, K=GF(q), L=GF(q²), M=q−1. Consider permutation powers on L whose unit-circle exponent is a binary Frobenius. Normalize that exponent to 1 modulo q+1 by postcomposing with a Frobenius. Write b for the resulting exponent on K, reduced modulo M. Suppose b or its inverse modulo M has binary weight two.

In this family the only four-uniform powers, up to Frobenius equivalence, are Bracken–Leander and its compositional inverse for m congruent to 2 modulo 4. Specifically, for weight-two b itself the normalized surviving exponent is 1+2^(m/2)(q+1). This is a written proof. The previously established antipodal classification supplies precisely the endpoint in which a bit of b is in position zero.

## Ground restriction

Inversion preserves differential uniformity and the normalization on the unit circle. It suffices to treat b=2^a+2^c for distinct positions in {0,…,m−1}. Let s=gcd(c−a,m). The original power can be a permutation only if m/s is odd, by the usual order criterion for 1+2^|c−a| modulo 2^m−1. The ground derivative at increment one is
`1+x^(2^a)+x^(2^c)`. Every nonempty fibre on K has exactly 2^s elements, by the kernel of this binary linear map. Thus four-uniformity requires s=2, since m is even and s contains its full factor of two. In particular m≡2 modulo four and m≥6.

For s=2 the image of the linear part is the relative trace-zero subspace for T=Tr_(K/F4). This follows from trace invariance under the even-step Frobenius difference, the intervening Frobenius preserving that subspace, and equality of dimensions. As m/2 is odd, T(1)=1. Consequently every y with T(y)=1 has four ground inputs.

## A parity coefficient supplies two further original inputs

The original normalized power has the form F(x)=x N(x)^h away from zero, N=N_(L/K), where 2h≡b−1 modulo M. If a,c are odd, b≡1 modulo three and three divides h. The norm-fibre theorem in the parent directory yields Δ≥10. Otherwise a,c are even. First suppose both are nonzero. Then h≡2 modulo three. We prove that some nonzero n∈K satisfies Tr_(K/F2)(n)=1 and T(n^h)=1.

In the group ring GF(2)[Z]/(Z^M−1) form the polynomial function
```
A(Z)=Σ_{l=0}^{m−1} Z^(2^l)
U(Z)=Σ_{j=0}^{m/2−1} Z^(h·2^(2j))
P(Z)=A(Z)(U(Z)+U(Z)^2+U(Z)^3).
```
For Z∈K* the parenthesis is the indicator of U=1, since U∈F4 and 1+(U+1)^3=U+U²+U³. The coefficient of the residue v=h+1 is one. Indeed v≡0 modulo three. A term of U³=U·U² has exponent h times the sum of a power of two in an even position and a power in an odd position, which is zero modulo three. Adding the power from A cannot give v. The other terms are indexed exactly by ordered pairs (k,l) satisfying
```
h·2^k+2^l ≡ h+1 (mod M).
```
Modulo three k and l have the same parity. On multiplying by two and inserting b, the equality becomes
```
1+2^a+2^c+2^k ≡ 2^(a+k)+2^(c+k)+2^(l+1) (mod M).
```
Positions below are cyclic modulo m. If k is outside {0,a,c}, the left side has four distinct bits and the right at most three. Each cyclic carry reduces the number of bits, so the equality is impossible. For k=0 the unique solution has l=0. For k=a, the left bits occupy 0,c,a+1. The even positions on the right are 2a,a+c, which are distinct; the odd position l+1 therefore forces l=a. Matching the even positions requires c=2a and a+c=0 modulo m. The alternative matching would force a=0. For k=c the symmetric requirements hold exactly in the same event: 3a=0 and c=2a. Thus the total number of terms is one or three. Reduction modulo two proves the coefficient claim.

The reduced polynomial of degree <M cannot vanish at all M elements of K*, so such an n exists. Set y=n^h. Each of the two roots of X²+X=n belongs to L outside K because its absolute trace is one. The two roots are conjugate over K and have norm n, as do their translates by one. Hence their derivative equals n^h=y. Along with the four inputs in K this gives at least six distinct original inputs. This argument also works if h is noninvertible.

## Endpoint and inversion

If one position is zero and the other is u, then h=2^(u−1), and the normalized exponent is 1+2^(u−1)(q+1). The W104 antipodal family classification for m≥4 leaves, in even m, exactly u−1=m/2 with m≡2 modulo four. That is Bracken–Leander; its ground exponent is indeed 1+2^(m/2+1), with gcd(m/2+1,m)=2. Inverting the power establishes the assertion for b inverse of weight two. There is no assumption on the other full-field exponents.

`coefficient.js` also tests the group-ring coefficient by ordinary modular arithmetic. The independent check directly counts indexed A·(U+U²) terms and uses the modulo-three vanishing of A·U³ on the target residue. Its output is summarized in `coefficient-counts.json`.

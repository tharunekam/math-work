# The first nonlinear block in an adjacent-triple collision

Use the notation and proof of [HighWordBound.md](HighWordBound.md). Let \(R\ge13\), \(M=2^R\), \(K=3R+4\), and \(N=A+B2^h\) with \(h\ge5R+8\). Suppose an arbitrary finite ordinary support of odd cardinality has factorial moment \(N\). The prior high-word bound implies \(h\ge2K+R+1\).

The complete ordinary prefix below \(2K\) comprises the three weights \(M,8M,8M^2\), followed by the set bits of

\[
 D=8M^3-1908M^2+138M-9
\]

shifted to start at exponent \(K\). This prefix has \(2R\) marks and exponent sum \(E_2=9R^2-2R-39\).

The next \(R+1\) bits, beginning at exponent \(2K\), form exactly the mask

\[
 m=
 \begin{cases}
 (M+5075)/3 & R\ \text{even},\\
 (5M+5075)/3 & R\ \text{odd}.
 \end{cases}
\]

These formulas account for the quadratic contribution of the preceding block. In particular they give a further family of lower bounds, with \(h\ge2602\) at \(R=13\).

## The quadratic contribution

Write \(q_d\) for the ordinary rows of the first three weights. Write \(q'_d\) after inserting the marks in \(D\) at exponents \(K+j\). Let \(J\) be the set of bit positions of \(D\), and write

\[
 U=\sum_{j\in J}4^j,\qquad
 2e_2(\{2^j:j\in J\})=D^2-U .
\]

Set \(V=2^K=16M^3\). The previously proved exact identity is

\[
 9+24M+Dq_2=V H(M),\qquad
 H=-1837-4761M-38236M^2-182952M^3+768M^4.
\]

Expanding \(q'_1\) with the subset rule, the degree-one term in the new weights is \(VDq_2\), the degree-two term is \(V^2q_3(D^2-U)\), and every higher term is a multiple of \(V^3\). Since \(q_1=A+V(9+24M)\), this gives

\[
 \frac{q'_1-A}{V^2}
 \equiv H+q_3(D^2-U)\pmod{2M}.
\]

Here \(V\) is a multiple of \(2M\), so all terms of degree at least three vanish after division and reduction. The original three-weight row gives \(q_3\equiv1+M\pmod{2M}\). The new second row satisfies \(q'_2\equiv q_2\equiv1\pmod{2M}\).

Only the lowest base-\(M\) digit of \(D\) contributes to \(U\) modulo \(2M\). That digit is \(M-9\), which has precisely the bits from \(0\) through \(R-1\) except bit \(3\). Every bit from later blocks contributes a multiple of \(4^R=M^2\). Therefore

\[
 3U\equiv (4^R-1)-3\cdot4^3
      \equiv -193\pmod{2M}.
\]

Also \(D\equiv-9\pmod{2M}\). It follows that

\[
 3(D^2-U)\equiv243+193=436\pmod{2M}.
\]

This yields the normalized residue

\[
 3\frac{q'_1-A}{V^2}
 \equiv -5511-14283M+(1+M)436
 \equiv M-5075\pmod{2M}.
\]

Expose the next \(R+1\) ordinary bits as the mask \(m\in[0,2M)\). Since \(h\ge2K+R+1\), the high term \(B2^h\) vanishes modulo \(V^2(2M)\). Contributions of two marks from this new block are divisible by \(V^4\). The later tail vanishes at the same precision. Thus

\[
 \frac{q'_1-A}{V^2}+m q'_2\equiv0\pmod{2M},
 \qquad
 3m\equiv M+5075\pmod{2M}.
\]

The residue is unique because \(3\) and \(2M\) are coprime. The two explicit formulas in the statement are integers by \(2^R\bmod3\). They lie in \([0,2M)\) since \(R\ge13\). This proves the word formula.

## Count, exponent sum and factorial bound

For even \(R=2l\), the mask is \((4^l+5075)/3\). For odd \(R=2l+1\), it equals the even mask at \(2l\), plus \(2^{2l}+2^{2l+1}\). At \(2l=12\) the even mask has bits

\[
 \{0,4,5,6,7,8,9,11\}.
\]

Increasing \(l\) by one adds exactly bit \(2l\), as follows by subtracting the two even formulas. Consequently the new block has count \(c\) and offset sum \(u\) given by

\[
 (c,u)=
 \begin{cases}
 \bigl(l+2,\ l(l-1)+20\bigr) & R=2l,\\
 \bigl(l+4,\ l^2+3l+21\bigr) & R=2l+1.
 \end{cases}
\]

There are \(n=2R+c\) forced marks below \(2K+R+1\). Their exponent sum is

\[
 L=9R^2-2R-39+2Kc+u.
\]

If \(n\) is even, odd cardinality of the complete ordinary support forces another mark at exponent at least \(2K+R+1\). Put

\[
 \epsilon=
 \begin{cases}
 1 & n\ \text{even},\\
 0 & n\ \text{odd},
 \end{cases}
 \qquad n_* = n+\epsilon,\qquad
 L_* = L+\epsilon(2K+R+1).
\]

Positivity gives \(n_*!\,2^{L_*}\le N\). Combining this with the earlier strict bound \(N<2^{h+2R+7}\) proves

\[
 \boxed{\quad h\ge L_*+\lfloor\log_2(n_*!)\rfloor-2R-6.\quad}
\]

| \(R\) | New marks \(c\) | Forced odd subset \(n_*\) | Sum \(L_*\) | Necessary \(h\) |
|---:|---:|---:|---:|---:|
| 13 | 10 | 37 | 2491 | 2602 |
| 14 | 9 | 37 | 2587 | 2696 |
| 15 | 11 | 41 | 3125 | 3253 |
| 16 | 10 | 43 | 3470 | 3607 |
| 17 | 12 | 47 | 4085 | 4242 |
| 18 | 11 | 47 | 4209 | 4364 |

The prior @YizhiJiao theorem handles \(R+2\le h\le5R+7\). Thus the displayed lower bound is necessary for every hypothetical odd-support collision with this triple shape and \(R\ge13\). Exponents are positive weight exponents throughout, so the canonical third index is \(h-1\).

## Verification

The standalone [exact verifier](verify_nonlinear_word.js) independently reconstructs both complete prefixes by ordinary dyadic inversion. It checks all intermediate residues, the parity-specific mask, counts, exponent sums, factorial comparison, and 168 complete decoder words at two high-exponent offsets for each \(13\le R\le96\). The [receipt](nonlinear-verification.json) records that finite coverage and the exact source hash.

The argument for unbounded \(R\) is the symbolic proof above. A core kernel replay is pending for the preceding first-block bound. This nonlinear extension currently has a written proof and exact arithmetic checks. The original unrestricted adjacent-support theorem remains open.

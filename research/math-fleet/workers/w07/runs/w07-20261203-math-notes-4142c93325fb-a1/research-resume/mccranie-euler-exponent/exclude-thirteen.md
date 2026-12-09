# Excluding Euler exponent thirteen

**Theorem.** Every odd-\(k\) hyperperfect solution with exactly three distinct prime factors has Euler exponent \(e=1,5,\) or \(9\). If \(e>1\), both ordinary exponents are at most 16.

The [profile argument](profile-bound.md) leaves only \(e=13\) to remove above nine. The proof below treats \(q\ge400\) symbolically and gives an exhaustive exact certificate for the complementary finite set of Euler primes.

## Large Euler primes force one profile

Suppose \(e=13,\ q\ge400\), and use the notation of the profile argument. Every reachable ordinary denominator factor product \(B_{\rm prof}\) is at most \(\Lambda^{26/5}\) except possibly at the final stage of the order

\[
 p\ \mathrm{introduced},\quad r\ \mathrm{introduced},\quad
 p^4\ \mathrm{exact},\quad r^2\ \mathrm{exact}.
\]

Here \(p,r\) label the order and initially carry no size ordering. Indeed all partial products through step three were bounded by \(\Lambda^5\). When both exponents are exact, the other orders give at most \(\Lambda^5\); in the displayed order the bound for first exponent \(c\ge6\), second exponent 2 is \(\Lambda^{2+2(c+2)/(c-1)}\le\Lambda^{26/5}\). A second exponent \(\ge4\) gives at most \(\Lambda^{13/3}\). For \(c=2\), \(\Lambda(\Lambda+1)^4\le\Lambda^{26/5}\) since \(\Lambda\ge36\) and \((1+1/36)^4<2<36^{1/5}\).

The stopping condition \(q^{13}\le28kB_{\rm prof}\) excludes every such smaller product: otherwise \(q^{8}<28^5 3^{26}<400^8\) because \(\Lambda=3k(q-1)<3q^2\). Hence the special final profile is compulsory. Its transitions give

\[
 p^3<\Lambda^2<9q^4,\qquad r<\Lambda p<3q^2p. \tag{1}
\]

Let \(M=p^4r^2,\ S=\sigma(M),\ N=k+1\). From \(q^{13}<2kS<2NM<2q p^4r^2\) and (1),

\[
 p^6>q^8/18,\quad p>q,\quad
 r^2>q^{12}/(2p^4)>2q^2p^2 .
\]

The last strict inequality uses \(p^6<81q^8\) and \(q>18\).

## A positive integer gap gives the contradiction

Set \(A=N(q-1),\ B_0=kq,\ h=A-B_0=q-N\), and \(g=B_0S-AM\). The Euler factor gives \(q^{13}g=kS+(k-1)(q-1)\), so \(g\ge1\) and \(g<2NM/q^{13}\). The integer

\[
 d=B_0pr-A(p-1)(r-1)
\]

is positive, since \(S/M>A/B_0\) and \(S/M<pr/[(p-1)(r-1)]\). Clearing the ordinary geometric factors yields

\[
 dM=B_0(p^5+r^3-1)+g(p-1)(r-1).
\]

In particular

\[
 d< \frac{B_0r}{p^4}+\frac{B_0p}{r^2}+
      \frac{2pr}{q^{12}}
   < \frac{B_0r}{p^4}+\frac1p. \tag{2}
\]

The middle term is \(<1/(2p)\) because \(r^2>2q^2p^2\). For the last one, \(4p^2r<12q^2p^3<108q^6<q^{12}\).

Put \(\ell=hp-A\); then \(d=A(p-1)-\ell r\). Since \(p>q\), we have \(p^4>2B_0\) and (2) gives \(d<r\). Thus \(\ell<0\) is impossible. If \(\ell=0\) then the prime \(p>q\) divides \(N(q-1)\), also impossible. Hence \(\ell\ge1\), so \(r\le A(p-1)-1\). Now \(p^3\ge B_0A\) would imply \(B_0r/p^4<1-1/p\), and (2) would give \(d<1\). Therefore \(p^3<B_0 A\).

Finally \(\sigma(r^2)<(r+1)^2\le A^2(p-1)^2\), and \((p-1)^2\sigma(p^4)=(p-1)(p^5-1)<p^6\). It follows that

\[
 kS<kA^2p^6<kB_0^2 A^4<kq^{12}\le(q-2)q^{12}.
\]

Adding \((k-1)(q-1)<q^2\) still gives strictly less than \(q^{13}\), contradicting \(q^{13}g=kS+(k-1)(q-1)\).

## Uniform bounds on ordinary exponents

If \(e\ge5\), the same profile proof works with any of the three primes \(s\) distinguished and saturated. Indeed all exponents are now either 2 or at least 4, and the ordinary denominator-growth estimates only use that dichotomy. The numerator of a representative for the other factors can contain at most one factor of 2, from an exact Euler factor. The saturated distinguished factor contributes at least one factor of 2 to the denominator, so \(v_2(L)\le0<v_2(N/k)\) suffices for separation.

The excess estimate (1) of [the profile proof](profile-bound.md) also holds. For \(s^c\) the other cofactor has divisor sum \(S'>2k\). The same cleared identity gives \(s^c<k(S'+s)\). If \(s\ge S'\) this would give \(s^2<2ks\) and hence \(s<2k<S'\). The other cofactor has abundancy less than \(N/k\), as follows directly by isolating \(s^c\) in the hyperperfect equation. Thus both estimates used for the excess persist.

For \(s\ge13\) one obtains \(s^c< s^{17}\) as before. For \(s=5\) the original \(K=96,\ k=3\) suffice. For \(s=7\) the product coefficient is at most \((7/6)(5/4)=35/24\), so \(K=96,\ k\le5\), giving \(s^c\le96\cdot5\cdot90^6<7^{18}\). For \(s=11\) the coefficient is at most \(11/8\), and \(K=32,\ k\le9\) give \(s^c\le32\cdot9\cdot270^6<11^{17}\). All ordinary exponents are even, so each is at most 16.

## Exact finite completion for \(q<400\)

For this part order the ordinary primes \(p<r\). With \(\mathcal A=Nq^{13}\), \(\mathcal B=k\sigma(q^{13})\), the ordinary cofactor satisfies

\[
 \mathcal B\,\sigma(M)=\mathcal A M+k-1,\qquad
 0<\mathcal A-\mathcal B=\frac{(q-N)q^{13}+k}{q-1}.
\]

Since \(\mathcal A/\mathcal B<\sigma(M)/M<(p/(p-1))^2\), one has

\[
 p<\frac{2\mathcal A}{\mathcal A-\mathcal B}
   <\frac{2N(q-1)}{q-N}.
\]

For fixed \(p^a\), write \(H=\sigma(p^a)\) and \(E=\mathcal A p^a-\mathcal B H\). Isolating \(r^b\) gives \(E r^b=\mathcal B H(1+\cdots+r^{b-1})-(k-1)>0\). Moreover

\[
 r^b[\mathcal A p^a-rE]=\mathcal B H+(k-1)(r-1)>0.
\]

The right side is less than \(E r^b\) because \(\mathcal B H(r+\cdots+r^{b-1})>(k-1)r\) for \(b\ge2\). Consequently

\[
                r=\left\lfloor\frac{\mathcal A p^a}{E}\right\rfloor,
          \qquad 0<\mathcal A p^a-rE<E.
\]

This determines the only possible \(r\), even if a numerical prime cutoff for \(r\) would be impractical. For all 37 Euler primes \(q<400\), the [standard-library certificate](verify_small_e13.py) enumerates the 3,411 possible \((q,k)\), the 1,153,821 choices of \(p\), and the 9,230,568 even power choices \(2\le a\le16\). For the 2,265,698 remaining odd integer candidate bases it checks the last exact identity. No solution remains even allowing composite \(r\). This finite computation and the large-prime proof together exclude \(e=13\).

# Complete exclusion of the quintic plateau with second-highest exponent three

The argument excludes every genuine denominator-three plateau with input degree five and output index of degree four. It covers all coefficient magnitudes, both signs of the input coefficients, signed interior output coefficients, vanishing optional terms and every terminal value. Combining it with the previous two-exponent reduction also excludes the other possible nonconstant square-output degree for a quintic input in the same strict plateau. The proof below uses ordinary integer valuations. The A087597 infinitude question remains open.

## Removing common zero digits

For one group of decimal jumps let the signed and unsigned values be \(E=\sum_n\epsilon_n d_n10^n\) and \(B=\sum_n d_n10^n\), with \(0\le d_n\le9\) and a sign \(\epsilon_n\) at each nonzero digit. For a nonzero group take \(t\) to be the least index with \(d_t>0\) and choose \(\sigma=\epsilon_t\). The units of \(E/10^t-\sigma B/10^t\) cancel exactly. Each higher contribution is \(0\) or \(\pm2d_n10^{n-t}\), a multiple of 20. Thus
\[
 E/10^t\equiv \sigma B/10^t\pmod{20},\qquad
 t=\min(v_2(E),v_5(E))=\min(v_2(B),v_5(B)).
\]
Reduction modulo ten also identifies which primes attain this minimum. If \(v_2(E)\le v_5(E)\), this already transfers the two-adic valuation. If \(v_2(E)=v_5(E)+1\), then \(E/10^t\) is two modulo four, as is its negative, and the congruence transfers that valuation as well. Finally, if \(v_2(E)\ge h+1,\ v_5(E)\ge h\), the first \(h\) digits vanish. If there are more than \(h\) trailing zeroes, \(2^{h+1}\mid B\) immediately. If there are exactly \(h\), then \(E/10^h\) is even and the congruence gives the same conclusion. The divisibility implication includes the zero word, for which \(B=0\). As a finite check I enumerated all 100,000 five-digit strings (allowing prescribed zeroes at either end). All 99,990 nonconstant strings satisfied the congruence. Of these, 22,224 had \(v_2(E)=v_5(E)+1\). The derivation applies to arbitrary lengths.

## Normalization and initial divisibilities

Take \(R=\pm(2P+3)=r_0+r_1X+r_2X^2+r_3X^3+r_5X^5\), with \(r_0\) positive odd and \(r_3r_5\ne0\). Normalize the quartic output index \(S=\sum_{i=0}^4s_iX^i\) by \(s_0\ge0\), so \(s_4>0\). The internal groups are \(E_i=-[X^i]R^2/8\), \(B_i=5[X^i]\bigl(S^2+S\bigr)\). Write \(y=2s_0+1\).

The allowed magnitude \(|r_5|=q10^J\) has \(q=2,4,8\). The leading coefficient of \(P\) has the same decimal order \(J\), and the scale theorem reduces \(J\) to \(0,1,2,3,4\) in degree five. After descent we reapply the integer coefficient filters. They give \(8\mid r_3,r_5\), \(20\mid r_1,r_2,r_3\), even \(s_2,s_3,s_4\), and \(r_1/4\equiv r_2/4\equiv s_1\bmod2\). If \(J=0\), \(5\mid r_0\). Thus \(K=v_2(r_5)\) ranges only over \(3,\ldots,7\), \(v_5(r_5)=J\), and \(1\le K-J\le3\).

At \(K=3\), \(E_5=-(r_0r_5+r_2r_3)/4\) has \(v_2=1,\ v_5\ge1\). The first summand in the numerator has valuation three and the second has valuation at least five. The two-adic valuation transfers to \(B_5=10(s_4s_1+s_3s_2)\), contradicting \(4\mid B_5\).

For \(K\ge4\) one has \(J\ge1\). The group \(E_8=-r_3r_5/4\) has \(v_2\ge5,\ v_5\ge2\). Its two common zeros and the extra factor of two imply \(100\mid B_8\) and \(8\mid B_8\), hence \(20\mid s_4\) from \(B_8=5s_4^2\). If \(r_2/4\) were odd then \(E_4=-(r_2^2+2r_1r_3)/8\) would have \(v_2=1,\ v_5\ge2\), impossible because \(4\mid B_4=5(s_2^2+2s_1s_3+ys_4)\). Therefore \(40\mid r_1,r_2\) and \(s_1\) is even. Now \(100\mid E_4,E_6\), where \(E_6=-(r_3^2+2r_5r_1)/8\). The two trailing zeros of \(B_6=5(s_3^2+2s_4s_2)\) force \(5\mid s_3\). Those of \(B_4\) then force \(5\mid s_2\).

## Cases \(K=4,5\)

At \(K=4\), \(v_2(E_5)=2,\ v_5(E_5)\ge1\). The new mod-20 rule gives \(v_2(B_5)=2\), whereas \(8\mid B_5\). At \(K=5\), \(J\ge2\), giving \(v_2(E_5)=3,\ v_5(E_5)\ge2\), hence \(v_2(B_5)=3\). In both cases the \(r_0r_5\) summand is the unique one of smaller two-adic valuation because \(64\mid r_2r_3\). In the latter case \(8\mid s_4s_1\) now forces \(v_2(s_3s_2)=2\), so \(v_2(s_3)=v_2(s_2)=1\). This gives \(v_2(B_6)=2\), although \(v_2(E_6)\ge3,\ v_5(E_6)\ge2\) force \(8\mid B_6\).

## Cases \(K=6,7\)

Write \(k=v_2(r_3),\ j=v_5(r_3),\ G=v_2(s_4),\ H=v_5(s_4)\). All four quantities are finite. Since \(J\ge3\), \(v_2(E_8)=k+K-2\ge7,\ v_5(E_8)=j+J\ge4\). Thus \(32\mid B_8,\ 10^4\mid B_8\), giving \(G\ge3,\ H\ge2\). If \(j=1\), the numerator of \(E_6\) has one term of five-adic valuation two and the other at least four, so \(v_5(E_6)=2<v_2(E_6)\). This contradicts \(125\mid B_6\), already forced by \(5\mid s_3,s_4,s_2\). Hence \(j\ge2\). The lower bounds \(v_2(E_4)\ge3,\ v_5(E_4)\ge2\) force \(8\mid B_4\). Since \(8\mid s_4,\ 8\mid2s_1s_3\), this gives \(4\mid s_2\).

* If \(k=3\) or \(4\), \(E_3=-(r_0r_3+r_1r_2)/4\) has \(v_2=k-2\) and \(v_5\ge2\). The product \(r_1r_2\) is divisible by 64. Transfer to \(B_3=5(ys_3+2s_1s_2)\), using \(16\mid2s_1s_2\), gives \(v_2(s_3)=k-2\). As \(64\mid2s_4s_2\), the resulting \(v_2(B_6)\) is respectively two or four. But \(v_2(E_6)=2k-3\), respectively three or five, since \(v_2(2r_5r_1)\ge10>2k\). In both cases \(v_5(E_6)\ge4\). The mod-20 rule transfers the exact two-adic valuation, giving a contradiction for each \(k\).
* Hence \(k\ge5\). Both terms in the numerator of \(E_6\) give \(v_2(E_6)\ge7,\ v_5(E_6)\ge4\), so \(32\mid B_6\). Since \(32\mid2s_4s_2\), \(8\mid s_3\). When \(K=6\), \(E_5\) has \(v_2=4,\ v_5\ge3\). The mod-20 transfer forces \(v_2(B_5)=4\). Both \(s_4s_1\) and \(s_3s_2\) are multiples of 16, giving \(32\mid B_5\) instead.
* At \(K=7\) one must have \(J=4\). The eighth word now has \(v_2\ge7,\ v_5\ge6\), hence \(128\mid B_8\) and \(10^6\mid B_8\). Thus \(G\ge4,\ H\ge3\). For group six, both valuations of \(E_6\) are at least four, so \(10^4\mid B_6\). In particular \(125\mid B_6/5\). As \(125\mid2s_4s_2\), this forces \(25\mid s_3\). Now \(625\mid B_5\). Yet \(E_5\) has \(v_2=5,\ v_5\ge3\). If the latter were exactly three the least-valuation rule would force \(v_5(B_5)=3\). Therefore \(v_5(E_5)\ge4\), giving \(v_2(B_5)=5\) by mod 20. The products \(s_4s_1\) and \(s_3s_2\) are each divisible by 32, hence \(64\mid B_5\). This completes the last case.

## Vanishing terms and exact scope

The only coefficients required nonzero at entry are \(r_0,r_3,r_5,s_4\). The exact values used for \(v_2(E_5)\) in all five \(K\) cases follow from the \(r_0r_5\) term strictly dominating \(r_2r_3\) in two-adic valuation, including when \(r_2=0\). Exact valuations of \(E_3,E_6\) were used only after a similarly strict comparison. A divisibility lower bound allows a zero group, and then \(B_i=E_i=0\). Thus no step divides by an optional coefficient or takes a finite valuation for it without first forcing that value. In particular, negative \(s_2\), zero \(s_2,s_3,r_1,r_2\), and \(s_0=0\) have not been omitted.

For general degree-five inputs in the same strict plateau, a nonconstant triangular output has even value degree \(d=\deg Q=5+u<10\), with \(u\) the second-highest supported input exponent, possibly zero. Thus \(d=6\) or \(8\). For \(d=6\), \(u=1\), so the input has only positive exponents \(5,1\), contrary to the proved two-exponent requirement \(5=3u\). For \(d=8\), \(u=3\) and the present proof applies. For an output index of degree four across *all* input degrees, a signed sextic family at larger leading coefficients remains open. No exploratory solver, Lean runtime, or official checker was used in this mathematical review.

| Reviewed source | SHA-256 |
|---|---|
| [Complete quintic exclusion](../fresh-positive/quintic-complete-obstruction.md) | fe6701b67218f0f521e5bc1c076aa1f917c16fa8761dbb129de16f3d71ffe45e |
| [Finite-construction prerequisites](../fresh-positive/quintic-construction.md) | e0ddf447c9c1ad4937d6357638d50ab6012ec5c5b4ffd81e34e46f56a39f0151 |
| [Independent normalization review](decimal-scale-normalization-review.md) | 3cf6730cae6e15b33a67cf850d89e01afbcd6ac6e56bad4877000106b79b6527 |
| [Two-exponent support reduction](../pell/two-exponent-cubic.md) | 81da51c119a5a3e7227b0eea0374aa631dd7c60c9502060657573d66e37ca8be |

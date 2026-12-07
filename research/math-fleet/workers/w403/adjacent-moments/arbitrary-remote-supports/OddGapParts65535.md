# All dyadic scales of the first 32,768 odd gap parts

Consider a positive affine family surviving the registered odd-cardinality assumptions of @kamijyojapan's adjacent-support reduction. Write its terminal orders as \(K=2^A<Q<2K\) and its gap as \(g=Q-K=2^s u\), where \(u\) is odd. Combining the factorial congruence with the width bound gives the following finite, reproducible necessary list without any cutoff on \(s,A\), the speeds, or the stationary supports.

For \(u\le65535\) the list contains 35,248 pairs \((u,s)\). Of the 32,768 odd parts, 8,256 have no remaining scale and 20,512 have exactly one. Every remaining exponent satisfies \(s\le20\). The largest number of retained exponents for a single odd part is 19. Each retained pair is a candidate. The conclusion applies to affine families; individual finite-support collisions require separate arguments.

Use \(F(n)=\operatorname{oddpart}(n!)\) and \(L(u)=\lim_j F(2^j u-1)\), from [DyadicGapKernels.md](DyadicGapKernels.md). The global test for \(s=1\) is \(L(u)=3\bmod4\). For \(s\ge2\) the first omitted odd-unit layer has index \(s+1\ge3\); hence \(F(2^s v-1)=L(v)\bmod 2^{s+1}\). Put \(\ell=A-s\). The terminal equality requires
\[
     L(2^\ell+u)=L(1)\pmod {2^{s+1}}.
\]
Indeed the two finite factorial arguments are \(K+g-1=2^s(2^\ell+u)-1\) and \(K-1=2^s2^\ell-1\), and \(L(2^\ell)=L(1)\).

For each \(u\) let \(b\) be the least precision with \(L(u)\ne1\bmod 2^b\), and \(h=\lceil\log_2u\rceil\). For \(\ell\ge h+b-1\), every \(1\le i<g\) has \(\nu_2(i)\le s+h-1\). Therefore the odd parts of \(K+i\) and \(i\) agree modulo \(2^b\). If also \(s\ge b-1\), the ratio of terminal factorials reduces to \(F(g-1)=L(u)\bmod 2^b\), impossible. We retain every remaining far exponent \(2\le s\le b-2\) allowed by the small-gap exclusion.

Only \(\max(1,h)\le\ell<h+b-1\) remain. For each such shift set \(w=\nu_2(L(2^\ell+u)-L(1))\). The necessary congruence gives \(s\le w-1\). Also \(K/g>(A-1)/2\) gives \(s<2^{\ell+1}/u+1-\ell\); the programs round this latter upper limit outwards. Test the original strict width inequality and the separately proved small-\(K\) results. If the residue is zero at the fixed computational precision, the archimedean upper bound suffices whenever it is below that precision. Both implementations check that all 65,075 near shifts and all diagonal valuations are resolved.

The implementations use two formulas for the same 22-bit unit. The JavaScript version computes the odd-layer product above \(u-1\). The Python replay computes \(F(2^{22}u-1)\) by division by two down to zero. Their complete masks have identical SHA-256 `f8aa1b0911ee60f31528a70535f3c0cd775292a5469382d89a44b79b1112c809`. In the hexadecimal table, zero-based line \(i\) corresponds to \(u=2i+1\), and bit \(s\) records retention of that scale. The table ends with a newline.

[All masks](gap-parts-65535.hex) · [JavaScript solver](verify-gap-parts-65535.cjs) · [Independent Python replay](verify-gap-parts-65535.py) · [Recorded checks](gap-parts-65535-check.json)

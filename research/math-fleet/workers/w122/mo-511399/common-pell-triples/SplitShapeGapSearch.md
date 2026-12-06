# Complete gap searches on the adjacent split class

The only non-Fibonacci adjacent split shape with \(s-r\le2800\), with unrestricted positive height, is \(r=25,s=105\). The same shape is the sole solution found by a separate Pell search with two small parameters and a 750-digit height parameter. Both results concern the factors defined in SplitShapeBinaryOrbits.md.

## A sharper finite test for every fixed gap

Write \(d=s-r,\ n=r+s,\ D=d^2,\ A=D(3D+16),\ b=3D+8,\ C=4D^2(D+8)\). With \(P=2n^3-bn\), the original integer identity is
\[
 (8dz)^2=P^2+A n^2-C .
\]
Test all \(n\le32(D+1)\) directly from the integrality condition \(d^2\mid4h(h+1)\) with \(h=r(r+d)-1\). At a larger \(n\), \(P>n^3\) and \(An^2/2<An^2-C<An^2\) since \(C/A<2D\). For a solution, the positive integer \(k=8dz-P\) satisfies \(k(2P+k)=An^2-C\). In particular \(k<A/(2n)\). Since then \(2P+k<5n^3\), it also satisfies \(k>A/(10n)\). Rearrangement gives
\[
 n-\frac{A}{4k}=\frac b{2n}-\frac{k^2+C}{4kn^2}.
\]
The magnitude is at most \(b/(2n)+A/(8n^3)+10C/(4An)<1\). Consequently it suffices to check the two integers \(\lfloor A/(4k)\rfloor,\lfloor A/(4k)\rfloor+1\), with \(k\le(3D+16)/64\). This enumeration covers all heights even when \(r\) exceeds the direct search limit.

The modulus \(M=d^2/\gcd(4,d^2)\) must divide \(h(h+1)\). For any \(p^e\Vert M\) the two factors are coprime. The \(h+1=r(r+d)\) branch is exactly \(r=0\bmod p^{e/2}\). Indeed \(e\) is even, \(v_p(d)\ge e/2\), and if \(v_p(r)<e/2\) then \(v_p(r+d)=v_p(r)\). On the \(h\) branch the program lifts every unit root of \(r(r+d)=1\bmod p\) through \(p^e\), treating the two lifts at 2 separately. CRT gives disjoint residue progressions \(r=r_0\bmod L\). The large-\(n\) search also imposes \(k=-P(2r_0+d)\bmod\gcd(8d,2L)\).

The complete run at \(1\le d\le2800\) had 40,742 residue progressions, 164,278,095 short candidates and 5,026 large candidates. Seventeen survived the modular square tests. Exact integer square roots recovered the Fibonacci gaps \(1,3,8,21,55,144,377,987,2584\) and the exceptional gap 80. The earlier direct search at \(d\le320\) checks the overlap by a different enumeration.

## An independent Pell search without a bound on the original fixed gap

Write \(r=gR,s=gS\) with coprime \(R<S\), and \(a=4h/(S-R)^2\) integral. All square \(a\) give square \(h\), a case already classified at all heights. For nonsquare \(a\), put \(K=g^2+a,\ y=S-R,\ x=g(R+S)\). Then
\[
 x^2-Ky^2=4,\qquad h=ay^2/4,\qquad z^2=1+aRS\,h .
\]
For every \(1\le g\le60,\ 1\le a\le2500\) with \(a\) nonsquare and \(1\le y\le10^{750}\), we enumerated all norm-four solutions. When \(K\) is a square, factoring \(x^2-Ky^2\) excludes positive solutions. Otherwise the elements \((x+y\sqrt K)/2\) of norm one are closed under multiplication and inversion. This follows directly from the parities forced by the equation for each residue of \(K\) modulo four. Their positive real values form a discrete group, so its least value greater than one generates the entire positive part. For \(K\ge17\), Legendre's convergent criterion applies since \(|x/y-\sqrt K|<1/(2y^2)\), and \(\gcd(x,y)\) is 1 or 2. We enumerate the primitive norm-four and norm-one convergents, doubling both coordinates in the latter case. Once a candidate is found we continue until every further convergent denominator is at least the candidate's \(y\), allowing comparison of the two cases. The small fields are checked directly. Powers of the resulting least unit give every \(y\) in the claimed domain.

Across 6,018 nonsquare fields, 145,291 parameter pairs and 777,164 powers produced 18,714,414 parameter tests. The parity, divisibility and coprimality conditions left 834,847. The sole survivor of the modular square tests was \(g=5,a=41,K=66\) at the first power, giving \(r=25,s=105\).

## Replacing the third coefficient

Take the complete two binary Pell orbits for \(B=4305\) from SplitShapeBinaryOrbits.md. At \(|k|\le256\) they give 1,025 distinct positive candidate inputs \(x=p_k^2-1\). Test every \(1\le c\le262144\) for \(1+cx\) square, thus testing \((1+x)(1+4305x)(1+cx)\) on this pool. The result contains all 2,050 controls \(c=1,4305\). Among 268,697,600 positions, 2,468 survived the modular search. The other 416 square incidences have 416 distinct coefficients. Thus no third coefficient in the stated range carries even two positive inputs from this pool. The paper's growth estimate shows that all positive binary-square inputs through \(10^{2000}\) lie in the searched interval.

Run `node verify-split-shape-gap-search.mjs` to reconstruct the three search outputs. The companion SplitShapeBinary.lean records five exact polynomial identities, including the signed square gap on the exceptional shape. Its source is available for the next native Lean bundle.

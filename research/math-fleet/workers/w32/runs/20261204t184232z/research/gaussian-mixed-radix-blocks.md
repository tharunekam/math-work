# Intermediate Gaussian radices and mixed two-step schedules

This extends the Gaussian seed recurrence in blob 3b42f6695a3ee40d8b56b36ab2a01c4429c38e01. All statements refer to the full sixteen-point seed at each digit, with its same two masks and all pairwise mixed terms. The complete vector difference digit is \(U=\{z:Nz\le29,\ z\equiv1\bmod(1+i)\}\), of size 52. Write \(\Lambda=(1+i)\mathbf Z[i]\). At a new radix \(\beta\), the complete vector difference set becomes \(U+\beta D\) and every preceding \(D\) has one fixed parity.

## One large radix

For a collection \(X\) of representatives of \(U\bmod\beta\Lambda\), the translates \(u+\beta D\), \(u\in X\), are pairwise disjoint. A collision would imply \(u-u'\in\beta\Lambda\). This gives
\[
 |U+\beta D|\ge |U\bmod\beta\Lambda|\,|D|.
\]
If \(N\beta>29\), four members of \(U\) in one class would have pairwise separations at least \(\sqrt{2N\beta}>\sqrt{58}\). Arrange their nonzero arguments in cyclic order. Some pair has angular gap at most \(\pi/2\), hence squared separation at most the sum of their two squared moduli, at most 58. Therefore each class has at most three points, yielding at least \(\lceil52/3\rceil=18\) classes. If \(N\beta>58\), the class spacing exceeds the full seed diameter \(2\sqrt{29}\), giving 52 classes.

For any bounded sequence of radices with every \(N\beta>29\), this yields at least \(52\cdot18^{j-1}\) difference vectors and at most \(16^j\) points in either mask at level \(j\). Every squared norm is at most \(\exp(O(j))\). The elementary divisor estimate in the previous note bounds its Gaussian representation count by \(\exp(O(j/\log j))\). Consequently the complete palette divided by point count grows exponentially. The result covers every such sequence, including intermediate norms 30 through 58.

## Arbitrary schedules with runs

Suppose each radix satisfies \(2\le N\beta\le C_*\) for a fixed \(C_*\). Let \(g\) be the number of steps with \(N\beta>29\) and \(s\) the number of nonempty maximal consecutive runs of the remaining steps. For a small step the seed \(U\) represents all \(N\beta\) classes of its parity modulo \(\beta\Lambda\). Indeed each such class has a representative of modulus at most \(|\beta|\le\sqrt{29}\), by the covering radius of \(\beta\Lambda\). Thus
\[
 |D_j|\ge52\cdot18^g\prod_{\rm small}N\beta.
\]
Expand the point recurrence into blocks. Each large singleton contributes at most 16 digit choices. A small run with product of modulus lengths \(P_0\) contributes at most \(900P_0^2\) distinct digit sums. Each such sum has modulus at most \(\sqrt{34} P_0/(\sqrt2-1)\), using \(\max_{a\in A_0}|a|=\sqrt{34}\) and the geometric series of reciprocal base products. The encompassing integer square gives the stated bound. The terminal seed contributes at most 16 further choices. Therefore
\[
 \frac{|D_j|}{|A_j|}\ge\frac{52}{16}(18/16)^g900^{-s}.
\]
After the same divisor estimate, this proves superlinear palette growth whenever \(g\gg j/\log j\) in the sense \(g/(j/\log j)\to\infty\) and \(s=o(g)\).

There is a second separation criterion for very large bounded radices. Write any consecutive low-order digit block ending at such a radix \(\beta\) as a prefix \(W\) before the scaled next block, and let \(\Gamma\) be the product of all bases in the prefix including \(\beta\). The vectors in \(W\) lie in a disk of radius at most \(|\Gamma|\sqrt{29}/[|\beta|(1-1/\sqrt2)]\). When
\[
|\beta|>\frac{\sqrt{58}}{1-1/\sqrt2},
\]
its diameter is less than the shortest nonzero vector of \(\Gamma\Lambda\). Distinct prefix vectors then stay distinct modulo \(\Gamma\Lambda\), and vector-set cardinalities multiply across that separator. In particular \(N\beta\ge677\) suffices. For each nonempty block, its two point masks are linked by a quarter turn and a translation and have the same size \(m\ge16\). Their difference has at least \(2m-1\) vectors, by ordering the torsion-free additive group lexicographically and taking an increasing chain in the sumset. Thus each separated block contributes vector-to-point ratio at least \(31/16\). A bounded schedule with \(\gg j/\log j\) such separators in the same divergent-ratio sense has a superlinear complete palette.

## Every fixed alternating period with one small and one large radix

Fix Gaussian \(b,c\) with \(2\le Nb\le29<Nc\), and use them alternately. Consider the grouped point digits \(X=A_0+bA_0\), their other-color counterpart \(Y=B_0+bB_0\), and their full difference
\[
 V=X-Y=U+bU,\qquad \gamma=bc.
\]
If \(J=|V\bmod\gamma\Lambda|>|X|\), repeating this block multiplies difference counts by at least \(J\) per repetition and point counts by at most \(|X|\). Norm sizes grow only exponentially, hence the actual palette-to-point ratio grows exponentially. A single extra low- or high-order seed changes only fixed factors in these bounds. At high order one may fix one difference word of the seed, and at low order one may fix one digit and retain a scaled copy of the preceding vector count. This covers either starting phase and both depth parities.

When \(Nc\ge174\), all \(V\) are distinct modulo \(\gamma\Lambda\). Indeed the diameter of \(V\) is at most \(2\sqrt{29}(1+|b|)\), and
\[
 58(1+1/|b|)^2\le58(1+1/\sqrt2)^2<174.
\]
The class spacing \(\sqrt2|bc|\) thus exceeds the diameter. In that range \(J=|V|\ge2|X|-1>|X|\).

The remaining range \(30\le Nc\le173\) is finite. The accompanying exact certificate handles all 92 choices of \(b\) and all 114 unit-associate classes of \(c\). Multiplication of \(c\) by a Gaussian unit leaves the subgroup \(bc\Lambda\) unchanged. Integer divisibility of \(z-z'\) by \(g=a+di\) is decided by the two integer coordinates of \((z-z')\bar g\bmod N(g)\). The program enumerates the actual grouped digit sets and applies this test to all 10,488 parameter pairs.

The strict inequality \(J>|X|\) holds in 10,472 cases. Every remaining case has \(Nb=2\), \(|X|=72\), and \(Nc\) equal to 32, 34, or 36. Across those cases \(J\) is respectively 64, 68, or 72.

### The three exceptional norm pairs

Here \(|b|=\sqrt2\) and \(V\) contains every odd Gaussian point \(z\) with
\[
 |z|\le (1+|b|)(\sqrt{29}-|b|)>\sqrt{72}\ge|\gamma|.
\]
Choose odd Gaussian \(w\) within distance one of \(\bar b z/[|b|(1+|b|)]\). Then
\[
 |w|\le |z|/(1+|b|)+1,\quad
 |z-bw|\le |z|/(1+|b|)+|b|.
\]
Both bounds are at most \(\sqrt{29}\). Since \(b\) is divisible by \(1+i\), \(z-bw\) is odd. Therefore \(w,z-bw\in U\), proving the disk inclusion in \(V\).

For repeated grouped digits the covering-radius argument now applies at base \(\gamma\). If the previous vector set contains its parity disk of radius \(R\), the next one contains its parity disk of radius \(|\gamma|(R-1)\): choose a residue digit of modulus at most \(|\gamma|\) from \(V\). The parity-disk radius grows proportionally to \(|\gamma|^m\) after \(m\) applications. It can start with either \(V\) or the ungrouped terminal \(U\), since both initial radii exceed \(|\gamma|/(|\gamma|-1)\). The full point sets have \(O(|\gamma|^{2m})\) members.

If an extra low-order seed remains, fix one of its digits \(u\in U\). The new difference set then contains all Gaussian integers of a fixed residue class \(u+c(h+\Lambda)\) in a centered disk of radius proportional to \(|\gamma|^m\). The subtraction of the fixed \(|u|\) from the radius has no effect on the order.

For completeness, any fixed Gaussian residue class modulo a nonzero Gaussian ideal has \(\gg T^2/\sqrt{\log T}\) distinct norms in a centered disk of radius \(T\). Write the ideal as \((g)\) and the class as \(h\). Start from represented positive integers \(s\) coprime to \(2N(g)\). These have positive constant times \(X/\sqrt{\log X}\) count up to \(X\), by finite inclusion-exclusion from Landau's theorem. Removing a split or ramified rational prime divides its multiples' count by its first power on the main scale, and removing an inert prime uses its square since represented exponents are even. For a Gaussian representation \(z\) of \(s\), \(z\bmod g\) is invertible. For each of finitely many invertible residue classes \(v\) choose a fixed nonzero Gaussian multiplier \(a_v\equiv h v^{-1}\bmod g\). For \(s\le T^2/\max|a_v|^2\), the point \(a_vz\) is in the required class and disk. Each output norm \(N(a_v)s\) has only boundedly many possible \(s\), proving the estimate.

The three exceptional norm pairs thus have at least the classical order \(n/\sqrt{\log n}\) on their complete disjoint levels. This finishes every fixed period-two schedule alternating a small and a large base, in either starting phase. Arbitrary mixtures of the exceptional and expanding grouped digit types, and longer bounded periods without a qualifying block estimate, require further analysis.

The finite certificate was computed using the exact sixteen-point masks given in the earlier inverse-spectrum report and exact integer residue classes. The mathematical tail argument covers all larger parameter values. No Lean verification is claimed.

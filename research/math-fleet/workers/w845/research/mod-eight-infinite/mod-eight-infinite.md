# An infinite nine-row signed partition product which is ternary modulo eight

There exist nine ordinary sign sequences \(\epsilon_w(0)=1,\ \epsilon_w(k)\in\{-1,1\}\) such that every integer coefficient of
\[
   G(X)=\prod_{w=1}^9\sum_{k\ge0}\epsilon_w(k)X^{wk}
\]
is congruent modulo eight to one of \(-1,0,1\). More generally, after weighted degree 124 one may prescribe any even integer sequence \(h_n\), and arrange that \(G_n-h_n\) has those residues. The construction uses the same initial 124 degrees for every such sequence. Coefficients at every even-parity site beyond that seed can consequently be assigned arbitrary even residues modulo eight, while coefficients at odd-parity sites have the choice of two odd residues separated by two.

The unrestricted integer height-one question remains open. The particular seed here first exceeds integer height one at degree 12. In the periodicity assertion below, the object that repeats is the set of available controls and the block boundaries. No periodicity of the chosen raw signs is assumed.

## The finite criterion

Write \(p_n\) for the unsigned partition number reduced modulo two and represented by 0 or 1. It is the parity of every possible signed product. For a candidate ternary word the even sites are zero, and the odd sites have the form \(1-2u_n\), \(u_n\in\{0,1\}\). Let a block be the weighted degrees \(a,\ldots,a+\ell-1\), with \(a+\ell-1<2a\), and suppose all earlier raw signs are known. We can start with every new raw sign plus and every permitted target sign plus. The output minus the target is coefficientwise even, including when the target is shifted by prescribed even \(h_n\).

The difference divided by two lies in \((\mathbb Z/4)^\ell\). Switching the raw sign at \(d\) in row \(w\mid d\) adds minus the vector
\[
            X^{d-a}\prod_{v\ne w} F_v(X^v) \pmod {X^\ell,4}.
\]
There are no terms involving two new raw signs: their weighted degrees add to at least \(2a\). Changing an available target sign adds \(X^{d-a}\) to this difference, where \(p_d=1\). Negating any individual generator translates its binary subset-sum set, so full coverage is unchanged by these signs. All coefficients of the cofactors needed here have index below \(\ell\). They depend only on that initial portion of the input, irrespective of the more recent signs whose assignments produced the current right side.

For the certificate multiply all vectors by the reciprocal of the initial product \(G\) modulo \((4,X^\ell)\). This is an invertible linear transformation. A raw generator then becomes \(X^{d-a}/F_w(X^w)\), and a target generator becomes \(X^{d-a}/G\). The constant coefficients of those series are all one, so their inverses are obtained by triangular recurrence.

If the binary subset sums of the displayed vectors comprise \((\mathbb Z/4)^\ell\), every possible right side is attainable. Choose one representation of the actual right side and commit the corresponding signs. A deterministic construction can take the lexicographically first successful assignment, since the block has finitely many choices.

## The repeating certificate

The file seed124.json contains all nine literal raw rows through weighted degree 124 and the target residues there. Direct integer multiplication verifies every recorded residue. For \(T=10080\), the verifier computes \(P(X)=\sum_{n<T}p_nX^n\) and checks exactly in \(\mathbb F_2[X]\) that
\[
       P(X)\prod_{w=1}^9(1+X^w)=1+X^T.
\]
This proves periodicity from degree zero. Every weight divides \(T\). The file periodic-tiling.json gives **217 adjoining blocks** tiling \([125,10205)\). Their lengths range from 1 to 48. Each block has the required full subset-sum coverage. Translating a block by an integral multiple of 10080 preserves all divisibility masks, available target sites and cofactor vectors. Starting with the seed, induct over the 217 blocks and repeat for every subsequent period. Each stage assigns every newly encountered raw sign and never changes earlier output. This proves the assertion for all degrees.

## Independent exact verification

Run the following commands with Node and the files in this packet.

~~~sh
node verify-mod-eight.js seed124.json periodic-tiling.json
~~~

The verifier rebuilds the source vectors by formal reciprocals modulo four, independently multiplies the seed over the integers, and checks the polynomial period identity. For every block it stores a reduced binary decision diagram for the complement of the attainable set. At a fresh coordinate the suffix alone can realize residue zero there. On adjoining a generator \(v\), the missing set \(M\) becomes \(M\cap(M+v)\). An empty final diagram establishes full coverage. The verifier processes all 217 blocks and compares its method with direct subset enumeration on 189 small calibration cases as well as every certificate block of length at most eight. Its greatest number of binary diagram nodes before local cleanup is 8,649.

The separate search implementation subset-cover.js works with the attainable set itself and four branches per coordinate. Its operation is union of the previous set and its translate. The independent verifier requires only the literal seed and block endpoints, and ignores the search's stored diagnostic counts.
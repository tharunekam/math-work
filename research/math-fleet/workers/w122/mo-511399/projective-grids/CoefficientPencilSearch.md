# Coefficient pencils through the original four- and five-mark curves

The 95 original curves supply 251 distinct pairs of positive coefficients. For every pair $(a,b)$, the search allowed every positive $c\le10^{12}$ distinct from $a,b$ with $\gcd(a,b,c)=1$, and tested every positive height $x\le8192$. It retained the 854 distinct coefficient triples with three or more hits. These consist of 788 with three hits, 63 with four, and three with five.

For a fixed height write $(1+ax)(1+bx)=d s^2$, with $d$ squarefree. A third coefficient can work exactly when $1+cx=dz^2$. The identity $ds^2\equiv1\pmod x$ implies that the possible residues of $z$ are exactly $sr\bmod x$ for $r^2\equiv1\pmod x$. The script exhausts each residue through $\sqrt{(10^{12}x+1)/d}$ and checks the resulting integral $c$. The 849,423,021 admissible events include repeated appearances of a coefficient at different heights and from different pencils. For the 251 source pairs, the elementary bound $8192\sqrt{(1+8192a)(1+8192b)}<6.3\times10^{13}$ keeps the residue products exact in integer-valued JavaScript numbers. The largest allowed numerator $10^{12}\cdot8192+1$ is also below $2^{53}$.

Signed sums of the point at zero and the individual marked points, followed by all rational two-torsion translates, give 114 curves with at least four positive inputs. The radius was four for the three-hit rows and five for the four- or five-hit rows. Seven expanded curves had five inputs, all among the eleven original five-input sources. Of the 114 curves, 29 are outside the original 95-model list.

Comparison with the independently classified 778-model union identifies one previous row, $(1,91,40314)$. The remaining 28 lie outside that union. None of the 854 three-mark pencil rows appears in the separate 16,032-model wide prescribed census.

Every one of these 29 coefficient triples has exactly its four discovered inputs at unrestricted positive height. Their square-class covers comprise 480 signatures. The two-field reductions use 73,824 complete orbit pairs, and 120 single-field reductions use 222 full generalized-Pell orbits. The per-model values are in pencil-external-models.json. The balanced convergent calculation and single-field exponent certificate are described in LargeOffConicFibers.md and SingleOrbitExponentBound.md.

Run node source-pencil-search.mjs to reproduce the construction. Run node verify-external-pencil-fibers.mjs for the unrestricted classifications.

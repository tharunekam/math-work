# Two further complete fibers of Sadowski's family

For t=213158159 and t=450616248767, the product (1+x)(1+(12t+7)x)(1+(12t²+19t+8)x) is a square at exactly five positive integers x. In ascending order these are:

| t | Positive inputs |
| --- | --- |
| 213158159 | 213158159, 401410073, 852632637, 4074911279, 1013893373391230430078983930428594394199348239 |
| 450616248767 | 450616248767, 848580706169, 1802464995069, 8614360517951, 42807189399525211505390639601713960830456782801142329515285951 |

Christopher Sadowski's family gives all five displayed marks. This result proves completeness on each of these two fibers. The associated Pell equations and the original question are described by Andrej Dujella on MathOverflow. https://mathoverflow.net/questions/511399/how-often-can-an1bn1cn1-be-a-square

Use the monic chart and the real elliptic logarithm of [the t=9932 proof](AllHeight9932.md). PARI's two-descent and Cassels pairing give rank upper bound three in fiber-47-2-2.json and fiber-47-3-2.json. Take the rational points of positive ordinate at original x=0,4t+1,(21t+13+3s)/2, with s²=33t²+46t+17. The three points together with two independent rational two-torsion points have independent mod-two Kummer images. The rows of independentCharacters in the mod-two squareclass test have the form [prime, root index, character bit mask], with roots −b,−c tested in that order. The five columns are the three points followed by the two corresponding torsion points. At a vanishing factor one uses the product of the other two differences. At the smaller parameter the rank-five rows come from 7,23,29, and at the larger from 11,13,17,41.

The [independent height bounds](../elliptic-height-bounds/RankThree.md) give D<10³¹ for the subgroup index modulo torsion, |mᵢ|<10³⁰√(log X+100), log X<10³⁰⁰, and rational torsion of exponent two. Thus the initial bound on the absolute coefficients is H=10³⁰⁰. The rigorous Carlson intervals establish ω>10⁻²⁰ for each model. The two pairs (s,h)=(1225,300),(160,35) have C=10ˢ,H=10ʰ. Both recorded four-dimensional unimodular bases have each squared Gram–Schmidt length greater than 19H², as seen from integer leading Gram determinants. The corresponding nonzero integer linear form has absolute value at least H/C, and the elliptic integral gives X≤(2D C/(ωH))².

The first pass gives X<10¹⁹⁵⁴, hence |mᵢ|<10³⁵. The second gives X<10³⁵⁴. The independently complete original-input scans through 10¹⁰⁰⁰ verify the five positive values in both cases. The numerical bounds above round outward. The two ranks, lattice inequalities, and finite range calculations cover every positive integer on the two curves.

Run node archimedean_rank_three.mjs to regenerate both lattice certificates. Run python check_archimedean_9932.py --all with python-flint for the separate interval and exact determinant verification of all three curves. The certified indices, heights and finite-field orders are reproducible with verify-rank-three.mjs in the neighboring elliptic-height-bounds directory.

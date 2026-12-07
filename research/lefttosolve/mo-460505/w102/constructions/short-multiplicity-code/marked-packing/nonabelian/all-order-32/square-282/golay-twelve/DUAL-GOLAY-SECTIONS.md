# The 24 Golay-missing hyperplanes bound exterior secant directions

Use the regular ternary weight-twelve-pivot setting of GOLAY-PIVOT.md. With t media in the rank-six hyperplane H, write n for the number of the 25−t exterior media whose affine direction from the pivot lies on a secant of two of the original twelve Golay points. Then

\[
n\le 11-t.
\]

In particular at least fourteen exterior media have directions off every original Golay secant. If n is at least 10−t, the vector sum of the exterior media in the chart centered at the pivot must vanish. For the two-medium case B=41 this strengthens the bound to **n≤7** for every possible hole set. The same bound holds in B=136 and B=459 except at two labeled hole sets in each section.

## A dual set of twelve directions

Write C for a 6-by-12 matrix of lifts of the Golay points. Its ternary row code is the self-dual [12,6,6] code, with 24 codewords of full weight. These words represent twelve projective functionals f on H, each missing every column of C. Choose signs on these functionals, arrange them as the rows of F and write M=FC. View each nonzero entry of M as the real number +1 or −1 according to its field value.

Two different rows of M agree in six and disagree in six positions. Indeed the sum and difference are both nonzero Golay words with disjoint supports, each of size at least six. Thus MM-transpose is 12 times the identity over the integers. The same holds for its column Gram matrix. In particular the determinant has 3-adic valuation six. An integer 12-square matrix of ternary rank r has determinant divisible by 3 to the power 12−r, by integral row reduction modulo 3. Since M factors through a six-space modulo 3, its ternary rank is exactly six. Hence F has rank six.

The column Gram identity gives C-transpose F-transpose F C=0 in the field. Since C has full row rank, F-transpose F=0. The six-dimensional image of F is therefore self-dual and all its words have weight divisible by three. Any three of the twelve row functionals are independent. A dependency with three nonzero terms would express a full-weight word as the signed sum of two different full-weight words, whose support instead has size six. Singletons and pairs are independent as well. By self-duality the image thus has distance at least six.

The weight distribution follows from the first and second coordinate moments. There are 728 nonzero words. Summing their weights gives 12 times 486, and summing their binomial second moments gives 66 times 324. The frequencies at weights six, nine and twelve are 264, 440 and 24. Original Golay points have weight twelve under F. The other two directions on any original secant have weight six by real orthogonality of the corresponding columns of M. The 132 secant-interior directions are distinct by five-column independence. These and the twelve original points account for all weights six and twelve, so each of the remaining 220 directions is annihilated by exactly three of the twelve functionals.

## Summing the actual host counts

For each f, use the three ambient hyperplanes with affine equation f(x)=c, where c ranges through the ternary field. Let u_f count internal media annihilated by f. All internal media are cap points distinct from the original twelve and outside their secants. Thus the sum of u_f over f is 3t.

Write m_0,m_+,m_- for the numbers of the exterior media taking each field value under f. Each exterior is nonzero from the pivot. Its direction cannot be a Golay point, since this would give a collinear triple of shorts. Therefore the sum of m_0 over f is 3(25−t)+3n. Neither nonzero cut contains the pivot or any of the original Golay points. Its weight is 3(u_f+m_c), and its actual internal host count is u_f+m_c−8. Summing the 24 nonzero cuts yields exactly

\[
\sum_{f,\ c=\pm1} h(f,c)=3(11-t-n).
\]

Their counts are nonnegative, giving the stated inequality. These are incidences counted with multiplicity. The twelve zero cuts through the pivot have aggregate host incidence 27+3n.

Let Δ_f=m_+−m_-. Since both nonzero cuts have nonnegative host counts, |Δ_f| is at most their sum for each f. Hence the sum of all |Δ_f| is at most 3(11−t−n). Modulo three, the vector with coordinates Δ_f is the word F times the sum of the exterior vectors. It has nonzero weight at least six unless the sum vanishes. At n≥10−t the discrepancy budget is at most three, so the vector sum vanishes. At n=9−t a nonzero sum must have weight six and hence lie on an original Golay secant.

In the two-medium quotient the sum of the 23 exterior images is minus the sum of their four holes. Among the seven surviving hole orbits only orbit 6 has zero sum. Its eight hole sets all contain a complete line parallel to B; the section test in MEDIUM-PENCIL-CENSUS.md leaves none in B=41 and two in each of B=136,459. The normalized coordinates and all 364 dual comparisons can be reproduced by running dual_golay.py.

There are two sharp equality profiles. At n=11−t every one of the 24 nonzero cuts has zero internal hosts. At n=10−t the total is three and the affine sum vanishes. Each Δ_f is then divisible by three. The total of their absolute values has the same parity as three, so a unique f has discrepancy +3 or −3 and all others have zero. Exactly one of the 24 hyperplanes contains three hosts and the other 23 contain none. At n=9−t with a nonzero affine sum, precisely six functionals have discrepancies of unit magnitude. Each contributes one host on its indicated side, and the other eighteen cuts contain none.

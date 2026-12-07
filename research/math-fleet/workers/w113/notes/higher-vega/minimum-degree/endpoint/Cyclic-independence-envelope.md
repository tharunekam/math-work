# The exact independence-sensitive spectrum of the regular cyclic family

Use normalized site capacities \(a_j>0\) at each of the six sites in column \(j\) of \(C_k\), and put \(S=\sum_j a_j=1/6\). Let \(p=\max_j a_j/S\) be the largest total column mass, \(\alpha\) the largest independent mass and \(\beta\) the true sparse-half minimum. The [regular cyclic degree equations](Cyclic-equality-family.md) give precisely these balanced columns when the minimum-degree constraints apply at every host site. Empty columns may be discarded. The results below range over all finite indices unless an index is specified.

The independence number is exactly
\[
                          \alpha=\max(1/3,p/2).
\]
At \(\alpha=1/3\), the exact feasible interval is \([1/72,1/54]\). The lower endpoint holds precisely when a consecutive cyclic block of whole columns carries half of the total mass. For \(1/3<\alpha<1/2\), set \(p=2\alpha,\ q=1-p,\ M=(5-\sqrt{13})/72\). The lower endpoint is \(pq/12\), always attained. The upper endpoint is
\[
                      \min\{p/36,\ pq/12+q^2 M\}.
\]
Every intermediate value occurs. The upper endpoint is attained exactly when \(p<(5-\sqrt{13})/2\); otherwise it is a strict supremum. At \(\alpha=1/2\) there is only the single nonzero column, with \(\beta=0\).

## Independent sets

Between distinct columns the earlier phase \(i\) joins every site of the later phase \(i+1\bmod3\). If an independent set meets all three phases, its greatest column index in each phase \(i+1\) is at most the least index in phase \(i\). Following these inequalities cyclically forces every selected vertex into the same column. A six-cycle on six equal weights admits at most half its mass, attained by its three alternating sites. If the set meets at most two phases, then in each column the two potential phases induce two disjoint matching edges on the four sites. It takes at most \(2a_j\) there, giving at most \(2S=1/3\) overall. A whole phase attains \(1/3\).

## A lower bound for every cut when \(\alpha=1/3\)

Allow the \(a_j\) now in arbitrary units and keep \(S=\sum_j a_j\), so total mass is \(6S\). Give each site either of two colors. Let \(s_i\) count the monochromatic edges inside the \(i\)-th six-cycle and \(e_{ij}\) count the monochromatic edges among the twelve cross edges from the earlier column \(i\) to the later \(j\). We prove that if \(\max_i a_i\le2S/3\), then *every* cut has total monochromatic edge mass at least \(S^2\).

Call a column pure when the opposite pair in each of its three phases has one color. A nonconstant pure column has \(s_i=2\), a constant one \(s_i=6\). Its majority color is the color held by at least two of its three phases. For two pure columns \(e_{ij}\) is a multiple of four. It is at least four when their majorities agree: the three phase colors of the later column cannot equal the opposite of the shifted earlier colors. For pairs of opposite majority it is always nonnegative. Therefore the contribution of the pure columns to the monochromatic mass minus \(S^2\) is at least
\[
             (A_+-A_-)^2,
\]
where \(A_\pm\) are the two sums of \(a_i\) by majority color. Indeed the pure diagonal terms are \(a_i^2(s_i-1)\ge a_i^2\); the pure pair terms \(a_i a_j(e_{ij}-2)\) are at least \(+2a_i a_j\) or \(-2a_i a_j\) according to the majority signs.

Every pair involving a nonpure column has \(e_{ij}\ge2\), since at least one opposite pair has both colors and meets both sites of the corresponding external phase. A nonpure column not colored alternately has \(s_i\ge2\), as the number of color changes around a six-cycle is even. An alternating column has \(s_i=0\), but it has \(e_{ij}=6\) against every exterior column. If \(\mathcal A\) is the set of alternating columns, the surplus from these cross pairs, less their diagonal deficits, is at least
\[
  2\sum_{i\in\mathcal A}a_i(S-a_i)-\sum_{i\in\mathcal A}a_i^2
          =\sum_{i\in\mathcal A}a_i(2S-3a_i)\ \ge0 .
\]
A pair of alternating columns contributes four times their weight product and is counted twice in the first sum with coefficient two. A pair with just one alternating column contributes four times its product and is counted there only once with coefficient two. The lower bound is strict when any alternating column is present: if one has mass smaller than \(2S/3\), its displayed term is positive, and if the only alternating column has mass \(2S/3\), its cross pairs with the other positive columns have strict surplus.

For a fractional half selection, independently give each whole site the first color with probability equal to its selected fraction. The expected monochromatic mass is the sum of the selected and complementary edge masses. The two are equal by regularity and the half-mass condition. Dividing \(S^2/2\) by \((6S)^2\) gives \(\beta\ge1/72\).

## Which cuts attain the lower endpoint?

All columns in an equality cut must be pure and nonconstant, by the strict surplus for every other type. The two majority weights must each be \(S/2\). In any ordered pair of opposite majority, equality in the pure bound requires \(e_{ij}=0\). Consequently the minority phase of the later column must be that of the earlier column plus one modulo three. Four consecutive runs of alternating majorities are impossible: representatives of four such runs would force the fourth minority position to be both the first plus three and the first plus one modulo three. There are at most three linear runs, hence the columns of one majority form a consecutive cyclic block of weight \(S/2\). A nonintegral fractional selector cannot evade this necessity: both color realizations of a properly split site have positive probability, and one can realize a nonpure opposite pair. Such a realization has strict surplus.

Conversely start the word at the beginning of a consecutive half-weight block. Give its columns one fixed nonconstant pure pattern, and the other columns the opposite of the appropriately shifted pattern. Every opposite-majority pair now has zero monochromatic cross edges. Within either block the minority phase stays fixed, giving exactly four monochromatic cross edges between a pair of columns. All bounds are equalities. The two colors have equal total mass since their majority columns do. This realizes the lower endpoint with a physical half.

At \(\alpha=1/3\), \(p\le2/3\). If \(p\le1/2\), the earlier cyclic prefix upper is \(5/288<1/54\). If \(1/2\le p\le2/3\), the [composition theorem](Sharp-cyclic-spectrum.md) gives \(\beta=p/36\). Thus the upper bound is \(1/54\); varying two column masses \(p,1-p\) for \(1/2\le p\le2/3\) fills the entire asserted interval.

## The full envelope above one third

Now \(p=2\alpha>2/3\). The exact composition is \(\min(p/36,pq/12+q^2\beta_L)\). The exterior's zero minimum is achieved on one column; \(pq/12<p/36\), so the lower endpoint follows. At fixed index \(k\ge2\), the sharp upper uses \(\beta_L=t_{k-1}/36\) from the [fixed-index theorem](Sharp-cyclic-spectrum.md). Positive maximizing exterior weights exist. If all \(k\) columns must be positive and \(k>2\), the lower endpoint is an infimum since an exterior on at least two positive columns has largest independent mass less than \(1/2\). Two columns attain it in the unrestricted-index family.

Over all indices the exterior minimum ranges through \([0,M)\). Indeed each fixed-index capacity simplex is connected, its continuous minimum function has zero at a one-column boundary and reaches its fixed-index maximum. Removing zero columns preserves the original physical graph on the support. Substitution gives the stated upper endpoint and its precise attainment criterion, using the unique crossing \(p_*=36M\) of the two upper functions. In particular the only independence value approaching the unrestricted maximum \(M\) is \(\alpha=p_*/2=(5-\sqrt{13})/4\).

For **finite proper blow-ups on \(n=6N\) vertices**, the ordinary independence number is exactly \(\max(2N,3a)\), where \(a\) is the largest column multiplicity. A specified integer independence number greater than \(2N\) therefore forces \(a=\alpha_{\rm int}/3\), an integer. Over all such graphs its largest sparse-half edge count is exactly \(\min\{aN,3a(N-a)+F(N-a)\}\), and its smallest is \(3a(N-a)\). Here \(F\) is the [finite-order optimum](Cyclic-finite-orders.md). The endpoint for \(a=N\) is zero.

[The verifier](verify_cyclic_independence.mjs) checks all 4,096 physical two-column color patterns, 335,922 ordered pure words through length seven, 12,895 independent patterns and 1,953,792 actual complete cuts on small weighted graphs, including both equality and strict instances of the contiguous-block characterization. Its physical edge counts and [original receipt](cyclic-independence-replay.json) are independent of the recurrence verifier.

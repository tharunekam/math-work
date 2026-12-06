# All positive marks on the rational isogeny class of (1,571,27409)

The published five-input curve and one additional primitive model account for every positive square product in this rational isogeny class.

| Primitive a,b,c | Positive input x | Positive square root of (ax+1)(bx+1)(cx+1) |
|---|---:|---:|
| 1,571,27409 | 47 | 1288224 |
| 1,571,27409 | 89 | 3340260 |
| 1,571,27409 | 189 | 10306360 |
| 1,571,27409 | 911 | 108838080 |
| 1,571,27409 | 564932600111 | 1679807844263723963040 |
| 26838,27408,27409 | 438536 | 1303971859136085 |

Each nonprimitive solution is obtained by multiplying the three coefficients by a divisor of the listed input and dividing the input by it. This rules out six marks throughout the class. The five-mark example is due to Petričević. [Statement and history](https://www.comima.mg/en/resources/dujella-2026-c1-05-produit-carre-six-valeurs/)

## Rank, torsion and an unconditional integral basis

Use Z=abc x+bc, Y=abc y, giving Y²=Z(Z−p)(Z−q) with p=15623130, q=15649968. The following three points were supplied by the earlier high-hit curve calculations. Direct substitution and full two-descent verify all three and their independence modulo torsion.

| Z | Y |
|---:|---:|
| 15650539 | 15650539 |
| 2973602410 | 161300089128040 |
| 501777099 | 10889733861531 |

The full local Kummer calculation at infinity and 2,3,5,7,19,71,571,27409 bounds the dimension of the two-Selmer group by seven. The global points and torsion span dimension five. Use the earlier Cassels pairing on this specific curve, with the branch ordering (−ab,−ac,−bc). Its two classes are (−14,−266,19) and (6,6,1). The verifier checks membership in all local images after reversing the branch order to (0,p,q). It independently checks the three tangent conics, primitive tangent hyperplanes, eight finite local points, precision sufficient for Hensel lifting and every Hilbert symbol. The real symbols are trivial since the paired entries are positive. At the remaining good primes use the good-prime lemma for this pairing. The resulting global pairing has bit one. The radical of an alternating form with this nonzero pairing has codimension at least two. The image of the rational group lies in the radical by reciprocity. This gives dimension five exactly and rank three, independently of any finiteness assumption on the Tate–Shafarevich group. The finite reduction orders 16,36,24 at 11,29,31 give torsion exactly (ℤ/2)². [Underlying pairing and source certificate](../../marked-curve-ranks/MarkedCurveRanks.md)

All subsequent heights use half the limiting logarithmic abscissa height. The exact six-doubling matrix intervals give least eigenvalue greater than 1.426123 and determinant below 17.1. For the duplication numerator and denominator the homogeneous resultant and real bounds give −307<h(Z(2P))−4h(Z(P))<100 on nontorsion points. [Height and determinant arithmetic](../two-more-five-mark-classes/README.md)

The gcd of the root gaps is the squarefree integer 6. At 2 and 3 the shared-root local estimate removes all losses on every double, with denominator of the doubled abscissa divisible by four at 2. Every other bad prime divides a unique gap to order one except 571, with gap valuation two. At depth one each double has unit duplication gcd. At 571 the valuation is at most four by comparing the numerator (n²−uvd²)² and denominator 4nd(n−ud)(n−vd) after translating a colliding root to zero. Hence the coarse uniform bound is

    exp(24 ĥ(P)) ≥ 64q(q−p)²/571⁴ = 721429214060556288/106302733681.

It gives ĥ(P)>0.65 throughout the nontorsion group, verified using exp(1)<2.72 and an integer comparison after raising to the fifth power. The full Mordell–Weil lattice packs balls of radius √0.65/2, while the displayed subgroup has covolume less than √17.1. Its index is therefore less than 6√17.1/(π·0.65^(3/2))<16. The two-descent excludes an even index. At every odd prime 3,5,7,11,13 the stored good-reduction characters span three dimensions, excluding all remaining possible index factors. This upgrades the earlier finite-prime basis computation to full saturation. [Shared-gap local theorem](../split-global-height/GlobalBound.md)

Mazur’s list and a nonsquare Frobenius discriminant for each possible odd degree exclude odd prime isogenies. Of pq,p(p−q),q(q−p), the middle product is negative and the outer products have odd valuation five at two. Consequently the three two-isogenous quotients have only one rational nonzero point of order two apiece and their lone dual two-isogenies return to the original curve. Each has the same odd torsion representation as the original. Only the displayed curve has full rational two-torsion in this class. [Full isogeny argument](../sadowski-rank-five/README.md)

## Reduction to 1,098 coefficient words

A positively marked point must satisfy Z=N/D>2q and q(q−p)D²<pN in lowest terms. It follows that h(Z)<2log Z and ĥ(P)<log Z+17. For M the maximum absolute coefficient in the displayed basis, ĥ(P)>1.42M² for nonzero words. Start David’s explicit bound with M<10³⁵⁰. To verify this starting estimate, take r=3, all Aᵢ=1000 and ℰ=e in the cited appendix. The translated short-model coefficient height and j-height are below 200, since q<16000000 and the expressions for their numerators and denominators are given in the earlier proof. All doubled generator heights are below 17. The period-area term is at most 3π√(q/(q−p))<230. The same integer B and differential conventions then give the contradiction M²<10³⁵³(log M)⁸ for M≥10³⁵⁰. [Explicit initial bound](../sadowski-rank-five/README.md)

The independent directed logarithm computation verifies ω>1/4000, and hence Z≤q+(8000/δ)² for a lower bound δ on doubled period distance. It computes Carlson intervals to 1520 digits and two unimodular lattice bases with squared Gram–Schmidt lengths greater than 19H². The successive coefficient bounds are 59 and 8. All 2456 nonzero words of radius 8 up to sign are checked by their period distances, giving M≤6. The subgroup torsion disappears on doubling. Torsion alone fails Z>2q.

All 1098 nonzero words of radius 6 up to sign give 4392 finite torsion-translated abscissas. Fifteen pass the two necessary rational inequalities. Of 109497 positive divisor tests in the common-origin reconstruction, 99 give an allowed first factor and six give integral remaining factors. All six products are squares. The reconstructed coefficient gcd and original integer products are verified in the script. [Common-origin criteria and sufficiency](../EffectiveAllRationalCharts.md)

```sh
node verify-logarithms.mjs
node verify-class.mjs
```

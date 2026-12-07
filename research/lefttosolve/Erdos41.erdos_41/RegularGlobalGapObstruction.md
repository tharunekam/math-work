# Full site-gap counts must oscillate at every multiplicative scale in a cubic counterexample

Let D be the entire positive site-difference set of an infinite B₃ set A⊂ℕ. Thus D includes gaps with both endpoints arbitrarily far from the counting interval. Write P(x)=|A∩[0,x]| and G(x)=|D∩[1,x]|, interpreted at the real endpoint by taking integer parts.

**Exact forward incidence inequality.** For every positive integer R,

    ∑_{a∈A} [G(a+R)−G(a)] ≤ 2R.

In fact each positive label y contributes at most two anchors a with a+y∈D. To see this take a+y=b−c with b,c∈A. Then b=a+c+y exceeds both a and c. Thus y=b−a−c has a primitive (one positive, two negative) representation. B₃ determines its single positive site b and its unordered negative pair {a,c}, by moving negatives across a competing equality. The anchor is one of these two sites. The sum over all A is meaningful since only finitely many terms can be positive. Positivity of y removes all possible cancellation exceptions.

**Consequence for the upstream statement.** If G is regularly varying of any real index, then the Erdős 41 counting liminf of A is zero. More generally, a counterexample forces constants L>1 and ε>0 such that every sufficiently large real window [R,LR] contains an increase of at least ε and a decrease of at least ε in the normalized full gap count g(x)=G(x)/x^(2/3). The ordered endpoints of the increase and of the decrease can be different. This is a condition on all actual site differences of the whole infinite set, rather than the positive pair sums of a finite initial segment.

Here are details giving the finite multiplicative-window assertion. If the original liminf is nonzero, there are constants 0<c≤C such that c x^(1/3)≤P(x)≤C x^(1/3) for all sufficiently large real x. The upper bound follows by counting all triples up to 3x. Positive differences between the first P(x) sites are distinct, giving G(x)≥binom(P(x),2). The single-anchor estimate in SignedSpectraBanachDensity.md using the initial P(x) anchors gives (P(x)−1)G(x)≤4x+O(1). Thus for large x there exist constants 0<m≤M with m≤g(x)≤M.

Take B≥2 so large that cB^(1/3)≥2C, and an integer k>12·2^(1/3)/(cm). Set T=B^k and η=m/(12T). Suppose the oscillation of g on [R,(T+1)R] is less than η, for a large integer R. Write λ=inf g on this interval, so λ≥m. For every a∈A∩[R,TR],

    G(a+R)−G(a) ≥ λ [(a+R)^(2/3)−a^(2/3)]−ηa^(2/3)
                 ≥ (m/3) R/(a+R)^(1/3).

The derivative bound supplies (2m/3)R/(a+R)^(1/3). The lost term is at most ηTR·2^(1/3)/(a+R)^(1/3), which is less than one third of the original derivative coefficient. In each band (B^jR,B^(j+1)R], for j=0,…,k−1, the anchor count is ≥(c/2)(B^(j+1)R)^(1/3). That band's forward incidence is at least c m R/(6·2^(1/3)). The k-band total exceeds 2R, contrary to the exact inequality. This proves positive oscillation η in every such window. Passing from integer R to arbitrary sufficiently large real starts only costs an additional fixed dilation (take the next integer).

This yields both signs. Increase the window factor a fixed number of times and partition into successive disjoint-in-interior subwindows of the preceding factor, each with oscillation at least η. If no ordered endpoints in the combined window give an increase of size η/4, then the infimum on any subwindow is at most its supremum minus η, and the supremum on the next is at most that infimum plus η/4. This forces successive suprema to drop by ≥3η/4, contradicting their common bounded range [m,M] after more than 1+4M/(3η) subwindows. The identical argument with signs reversed forces a decrease. Infima/suprema cause no attainment issue, as every ordered pair across subwindows obeys the assumed bound.

A regularly varying G comparable to x^(2/3) has index 2/3: iteration of the defining ratio at a single fixed scale would otherwise contradict the boundedness of g above and below. Consequently the ratios g(tx)/g(x) tend uniformly to 1 for t in any fixed compact scaling interval [1,L]. Uniformity follows directly by comparing monotone G between finitely many neighbouring mesh points and then refining the multiplicative mesh. This contradicts the forced two-sided oscillation, settling the stated conditional version of the original real-valued liminf.

## Paired regularly varying counts

There is also a no-cap result with no fixed choice of critical dimension. If P and G are regularly varying with positive indices α and β and α+β=1, then P(R)G(R)=o(R). For a fixed K>1, divide the forward inequality by P(R)G(R) and sum only over R<a≤KR. Regular variation and monotonicity give uniform convergence of G(R(t+1))/G(R)−G(Rt)/G(R) to (t+1)^β−t^β on [1,K]. The scaled counting measures of A, normalized by P(R), converge on this compact interval to the Stieltjes measure d(t^α), by convergence on subintervals and continuous approximation. Hence

    limsup_{R→∞} P(R)G(R)/R ≤ 2 / ∫₁ᴷ [(t+1)^β−t^β] αt^(α−1) dt.

The denominator grows as αβ log K, giving the claim. If α+β>1 even a single fixed K contradicts positive-index regular variation of P(R)G(R)/R. No conclusion of this type at arbitrary indices uses a cubic upper bound on the enumeration.

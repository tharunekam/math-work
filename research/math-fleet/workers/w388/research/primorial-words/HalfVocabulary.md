# Recovering the primorial covering height from growing-rank offset families

Let L=log x and l=log L. All assertions below concern sufficiently large x. Define

$$
 k=\lfloor L/l^{3/7}\rfloor,\qquad
 \varepsilon=l^{-4/7}\log l,\qquad \delta=1/(L l^{8/7}).
$$

For an integer D≥x/3 let T=⌊εD⌋, w=√T log T/4, and consider only w≤x. For every unit phase r modulo the primorial P(w), set

$$
 E_r(D)=\{d\in\{1,\dots,D\}:\gcd(r+d,P(w))=1\}.
$$

A k-subset physically occurs in phase r if, at some ordinary reduced residue a≡r mod P(w) of P(x), its elements are exactly the offsets of the next k consecutive reduced residues of P(x), all without wraparound. A(x) is the maximum D having a phase r with |E_r(D)|≥k such that at least half of its k-subsets physically occur. Set A(x)=0 for an empty family. This statistic has no Y in its definition. It allows independent occurrence locations for different k-subsets. One can enumerate it from the finite primorial wheel at x because w≤x bounds D.

For the registered cover maximum Y and some absolute implied constants,

$$
 (1-2\varepsilon)\,Y(\lfloor x(1-\delta)\rfloor)-1
 \;\le A(x)\le\frac{Y(\lceil x(1+\delta)\rceil)+1}{1-\varepsilon}.
$$

In particular A(x)/Y(x) tends to 1 in natural density. Quantitatively, on [X,2X] the ratio is 1+O((loglog X)^(−4/7)logloglog X) outside a proportion O((loglog X)^(−4/7)/logloglog X). This is an extremal-statistic equivalence, not an explicit order-of-growth theorem for Y.

## Lower inequality from the optimizing cover

Let u=⌊x(1−δ)⌋, H=Y(u), D=⌊(1−2ε)H⌋. The elementary zero-class cover gives H≥u−1, so D≥x/3. Use the known Jacobsthal upper bound H≪x²/L². For the T,w specified by D we have log T≍log w≍L, w²/H≫εL²→∞, k+1<w<u, and x/T≪ε⁻¹. Write U for all old-cover sites surviving the prefix through w, inside [1,H].

We use François Brunel's translated-window stock and full exposure estimates for the genuine optimizing phase vector. Every interval of T sites inside [1,H] has at least cT l/L² prefix survivors. With each t∈U associate its full old-row charge C(t) from SaturatedPhases.md. The mean charge in any such T-window is
$$
 \mu\ll\frac{H}{w\log w\,l}+H^{1/4}L^{O(1)}
 \ll\frac{\sqrt H}{L² l\sqrt\varepsilon}.
$$
The original upper-sieve proof uses one interval of length T and the whole H-interval for each old row, so displacing the T-window preserves the estimate. The logarithmic powers in the tail accommodate every displayed power of l, since H≫x. The stock estimate is the substantive near-square-root input from the donor analysis. This deduction does not derive it solely from the ordinary linear sieve at s=2.

Choose anchors from the first full T-window, lying before H−D. For an eligible anchor a, partition its D-site forward arm into full T-blocks; when a final fragment remains, add the final T-window ending at its right endpoint. These windows lie in [1,H], cover the arm, and have overlap multiplicity at most two. Thus the sum of their survivor counts is at most twice the true arm stock, and the mean arm charge is ≤2μ. The disjoint original blocks give a stock lower bound ≫D l/L²≫k. This treatment keeps the small remainder inside the old cover.

By effective PNT the fresh band (u,x] has R≍xδ/L prime labels; a classical PNT error O(x/log³x) for the Chebyshev function is sufficient here. The chosen parameters give
$$
 \frac{k\mu}{R}\ll
 \frac{k\sqrt H}{xL l\sqrt\varepsilon\,\delta}
 \ll (\log l)^{-1/2}.
$$
The factor H^(1/4)L^O(1) remains negligible individually in this comparison. Almost every anchor in its T-window therefore has charge ≤R/4. At each of those anchors, the binomial incidence identity and Markov give a 1−o(1) fraction of k-subsets with total additional charge ≤R/4. The greedy repair preserves these marks and covers all other sites in [1,H]. The original prefix fixes the anchor's phase r throughout the construction. The spare primes provide an ordinary nonwrapping witness, as in SaturatedPhases.md. For large x the fraction exceeds one half, proving the lower bound for A.

## Upper inequality from the last window

For any eligible D, the bound w≤x implies log D≍L. The ordinary one-dimensional upper sieve to a small power of D gives |E_r(D)|≪D/L uniformly in r. The last T positions have at least cT l/L² allowed offsets, by the same uniform translated-window lower bound at w=√T log T/4. A uniform k-subset of E_r misses that last window with probability at most
$$
 \exp\{-c k\varepsilon l/L\}\le\exp(-c'\log l)=o(1).
$$
Hence every phase with at least half its subsets physically realized has an actual word whose final offset is >D−T≥(1−ε)D. Its open span contains exactly k−1 internal units. Use k−1 distinct primes between x and ⌈x(1+δ)⌉ to cover them separately. The other sites are already covered. This gives (1−ε)D−1≤Y(⌈x(1+δ)⌉). It also shows that replacing one half in the definition by any fixed threshold strictly between zero and one yields the identical squeeze.

## Passage to natural density

For t in [log X, log(2X)], let F(t)=log max(1,Y(⌊e^t⌋)). It is monotone with F(t)=O(t). Choose a single h of order δ(X) larger than both relative displacements, including ceiling errors, for every x in [X,2X]. Cancellation of the integral's interior gives
$$
 \int_{\log X}^{\log(2X)}(F(t+h)-F(t-h))\,dt
 \le 2h F(\log(2X)+h)=O((\log\log X)^{-8/7}).
$$
Markov at height ε(X) bounds the exceptional logarithmic measure by O(l_X^(−4/7)/log l_X). Ordinary proportions on a dyadic interval differ by at most an absolute factor. For integer x one can enlarge h by O(1/X) so each exceptional integer controls the same lower threshold on its adjacent unit interval; the floor functions are monotone and the extra term in the integral is negligible. On the rest, both displaced Y-values have ratio exp(O(ε)) to Y(x), giving the announced bounds. This comparison preserves actual consecutive-gap order and the original optimum.

[OpenAI, A quadratic bound for Jacobsthal’s function, Theorems 1.1–1.2](https://github.com/openai/math/tree/adc7f1241/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026).

The stricter 1/56 logarithmic-rate specialization below uses the full published power saving. The exponent 4/7 in the weaker-input case balances three elementary losses; no optimality is asserted. Writing k≈L l^v, ε≈l^(−r), δ≈1/(L l^(2r)), the upper window hit requires v+1−r>0 for a saving, while the lower repair ratio has exponent v−1+5r/2. At r=4/7 and v=−3/7 a single log l factor in ε gives strict savings in both. The new phase statistic uses earlier finite binomial and repair identities, Brunel's full-height stock and exposure inputs, and his earlier dyadic method for the centered two-gap radius.

[Brunel, translated-window footprint and density comparison](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L9180-L9526).

## A logarithmic rather than iterated-logarithmic error

A stronger published height bound sharpens the rate of the preceding equivalence. Suppose, for a fixed 0<σ<1, that Y(u)≪u²/(log u)^(2+σ). Take r=σ/7, k=⌊L^(1+r)⌋, ε=L^(−r), δ=L^(−1−2r) in the same finite statistic A. Then its two pointwise inequalities above hold with these parameters, and on [X,2X] its ratio to the true Y is 1+O((log X)^(−r)) outside a proportion O((log X)^(−r)).

Indeed now √H≪x/L^(1+σ/2). The conditional stock ratio kμ/R is
$$
 O\left(\frac{k}{L^{2+\sigma/2}\,l\,\sqrt\varepsilon\,\delta}\right)
 =O\left(\frac{L^{7r/2-\sigma/2}}l\right)=O(1/l).
$$
The endpoint-hit exponent kεl/L is asymptotic to l, so a positive fixed fraction of physically realized words must meet the last window. The small T-window conditions hold because w²/H≫L^(2−r), and the tail still absorbs every fixed logarithmic power. The displacement has δL=L^(−2r), and Markov on each dyadic interval at threshold L^(−r) proves the advertised error and exception rates. The prime stock required is ≍x/L^(2+2r); effective PNT gives this with fixed slack.

Rahil Banthia has published the exponent σ=1/8 for this actual prime-covering function. Substitution gives k=⌊(log x)^(57/56)⌋ and r=1/56. This stronger specialization credits that 2026 theorem, including its own separate Lean environment. The new density comparison is a mathematical deduction using Brunel's translated-window exposure estimates as well. It has no claim of a kernel proof of the entire asymptotic chain at the present FormalConjectures pin.

[Banthia, registered prime-cover and Jacobsthal statements and proof](https://github.com/anotb/erdos-687-palomar/tree/448df91424da4b0908348bfaa4b92a6275d7cfb0) · [Palomar record](https://delphi.science/r/palomar/PALOMAR-2026-12-04-000091).

## Finite reproduction and formal scope

The companion program checked 12,770 phase/length/rank combinations in 60 parameter rows through 17#. Among them 3,553 cross the exact left-part binomial capacity and have an observed word meeting the final quarter. On the ordinary 17# wheel with prefix 5# and k=6, the largest D≤70 satisfying the half threshold is 51. At phase 19 modulo 30, 496 of 924 eligible sets occur. Small wheels also received an independent explicit enumeration of every eligible subset. These finite parameters are selected for reproducibility rather than a numerical test of the large-x theorem's rate.

The new HalfVocabulary.lean source formulates the finite phase-capacity implication and its fresh-prime closure directly with the official Erdos687.Y, using the earlier AdmissibleIncrement.patch and the pin's Nat.Prime.dvd_primorial_iff. Its independent kernel replay is outstanding. The analytic comparison above remains a paper argument.

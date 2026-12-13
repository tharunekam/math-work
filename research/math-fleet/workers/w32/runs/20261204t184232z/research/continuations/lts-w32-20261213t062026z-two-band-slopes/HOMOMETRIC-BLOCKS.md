# Full nonbinary homometric blocks: growing multiplicity at every pin and compact-family obstruction

RESEARCH_ONLY, target Erdos661.erdos_661. These are higher-rank additive polynomial masks, not the previous proportional two-band family or an independent multiquadratic binary sign cube.

## Construction

Take d distinct positive rational primes b_j, h=2^d, and the real integer polynomial alphabet
\[
 H_e=\prod_{j=1}^d f_{j,e_j},\qquad f_{j,0}=1+b_jz,\quad f_{j,1}=b_j+z.
\]
All H_e H_e* equal one Laurent polynomial W. Let F={0} union {H_e}. Choose nonnegative integer shifts s_0=0<s_1<...<s_k, adjacent gaps at least d+1 so the coefficient bands are disjoint. A point polynomial is
\[
 P=\sum_{j=0}^{k-1}z^{s_j} F_j+\epsilon z^{s_k}H_0,
 \qquad F_j\in F,\ \epsilon\in\{0,1\}.
\]
Color by parity of the number of nonzero F_j plus epsilon. Each color has exactly n=(h+1)^k, since each word has exactly one toggle of each color. All polynomial points distinct by their disjoint supports. Choose a unit-circle parameter z decoding actual cross autocorrelations and avoiding all endpoint coincidences; finite Laurent polynomial avoidance gives such rational unit parameters.

Every pin with r zero slots has at least
\[
 k+1+(h-1)r
\]
distinct opposite points at the same actual squared distance W(z). For each active slot remove its factor polynomial; for each zero slot insert any of h H_e; also toggle epsilon. Every such change reverses parity, and its actual squared norm equals W(z) because z^s has unit modulus. The witnesses are distinct and no other edges are assumed to have this label. For fixed d>=1 and k->infinity the minimum guaranteed pinned fiber grows as log n, faster than sqrt(log n). This is a necessary multiplicity phenomenon, not a bound on the *complete* palette.

As in TWO-BAND-SLOPES.md one can choose gamma from arbitrarily separated split-prime blocks after bounding all coefficients, append one private split prime to avoid finite exceptional angles, and use z=gamma/conj(gamma). Clear the common complex denominator by conj(gamma)^D, D=s_k+d. The resulting actual Gaussian integer coordinate set has radius at most B|gamma|^D, q=N(gamma)^D, R/q<=B/sqrt(q), where B is the maximum coefficient l1 norm. A degree-D endpoint with leading coefficient not divisible by any selected p has exact reduced rational denominator q before clearing. For any selected p larger than coefficients, a toggle-only edge has norm divisible by p^D. An edge changing the first slot from H_e to distinct H_f and also toggling the anchor has nonzero constant and leading coefficients; its squared norm is a unit at every selected p. Such edges reverse parity because the slot change preserves nonzero count and the anchor flips. Thus selected divisors are genuinely pair-dependent; no selected prime divides the entire spectrum. Unselected common factors are possible. Growing weighted prime mass is compatible with arbitrarily small R/q by the classical divergence for split primes, not demonstrated solely by the finite six-prime cases. This construction does not cover most edges by large divisors.

## Exact local difference alphabet

Let B0=product b_j and a_e=H_e(0)=product of the flipped primes. The a_e are distinct positive integers and lc(H_e)=B0/a_e. For an ordered pair e!=f, the constant and leading coefficients of H_e-H_f have opposite signs and are nonzero:
\[
 c_0=a_e-a_f,\qquad c_d=B0(1/a_e-1/a_f).
\]
Their quotient recovers a_e a_f=-B0 c_0/c_d. Given the difference and product of two positive numbers, the ordered pair is unique (if x-y=u-v and xy=uv then (x-u)(x+v)=0 and x+v>0). Differences with zero have same-sign endpoints and uniquely identify e and sign. Consequently every nonzero ordered difference of distinct alphabet entries is unique, so
\[
 |F-F|=h^2+h+1=:Q.
\]
For each of the Q^k local difference words choose representatives in F x F, then choose the anchor toggles separately so the two points have opposite parity. This yields at least Q^k actual directed difference polynomials, irrespective of anchor parity. Distinct local words give distinct difference polynomials because the coefficient bands are disjoint. Their physical norms may coincide; no claim of injectivity is made here.

## Bounded coefficient reciprocal-factor cap

Let all cross differences be nonzero integer polynomials of degree <=D and coefficient magnitudes <=C, C>=1. For exact-decoding angles, the actual fiber of an attained squared norm contains at most
\[
 2(D+1)C\,2^{D/2}
\]
distinct difference polynomials. Proof: strip monomial z^s to a polynomial F with nonzero endpoints, degree m<=D. The largest nonzero Laurent lag m is fixed by FF*, since both endpoint coefficients are nonzero. There are at most D+1 shifts. Let F#(z)=z^m F(z^{-1}); its primitive factorization satisfies FF#=z^m FF*, a fixed integer polynomial. Over Q choose primitive integer irreducible representatives, paired by reciprocal up to sign. Self-reciprocal multiplicities are fixed. For each nonself orbit of degree e with total multiplicity t, F has at most t+1<=2^t possible allocations, because FF# fixes each paired multiplicity to t. Scalar content magnitude is fixed by the content of FF# (Gauss lemma), allowing only two signs.

Let L be the total multiplicity in degree-one nonself orbits. Such a primitive integer linear factor az+b has a,b!=0 and |ab|>=2: if |ab|=1 it has root +/-1 and is self-reciprocal. Every allocation retains |ab| under reciprocal. From the endpoints of any representative F, product of their absolute values is <=C², hence 2^L<=C². Other nonself irreducibles have degree at least two, so total t over all nonself orbits is <=L+(m-L)/2. Multiply allocation counts to obtain <=2^{m/2} C, then include signs and shifts. This bounds actual difference labels under exact scalar decoding, not arbitrary physical angles. In particular we have not assumed a non-self-reciprocal irreducible must have degree >=2 without treating rational roots separately.

For the block masks C=product(1+b_j), independent of k for fixed d. It follows that
\[
 K\ge \frac{Q^k}{2(D+1)C2^{D/2}}.
\]
In the compact adjacent layout s_j=j(d+1), D=k(d+1)+d. Divide by n=(h+1)^k. The exponential base is
\[
 \frac{Q}{(h+1)2^{(d+1)/2}}=
 \frac{h+1/(h+1)}{2^{(d+1)/2}}>1
\]
for every d>=1. Thus for each fixed d, as k grows, K/n grows exponentially up to the linear-in-k prefactor, despite the guaranteed logarithmically growing pinned multiplicity at every point. More generally the displayed finite bound applies to arbitrary disjoint shifts with the stated D, but need not exclude wider layouts. It does not cover arbitrary sparse submasks, simultaneously varying d with uncontrolled C, or accidental scalar autocorrelation mergers.

## Sidon shift obstruction

When the differences s_i-s_j for i>j are all distinct and spaced by more than 2d (e.g. s_j=L(2^j-1), L>2d), the full autocorrelation separately decodes every cross-band product. Choose a pin whose nonzero-slot parity is the majority among all words; at least n/2 opposite targets have the opposite anchor toggle. The anchor displacement is the same nonzero +/-H_0 for all these targets. Each of its decoded cross-products with another slot determines that slot displacement uniquely by cancellation in the Laurent polynomial field. Therefore those >=n/2 actual target distances from this pin are pairwise distinct. This is an exact bound for the full Sidon block family; not for arbitrary sparse masks or unresolved lag overlap.

## Complete experiments and review

homometric-blocks.js: 26 AP, jittered and Sidon configurations, 518626 mixed edges; complete exact Gaussian squared norms and Laurent autocorrelation signatures, bijective actual decoding in all cases, 30868 directed designated witnesses, all raw R<q. The jittered control preserves degree and per-band alphabet, but not necessarily actual physical radius. The Sidon control changes degree and physical scale. Twelve of the 26 have gcd-one squared-distance spectra; the others are not called primitive.

block_replay.py: independently reconstructs the point polynomials, evaluates by homogeneous Horner, counts all pinned physical histograms, gcd and raw subperiod, and reproduces all 26 earlier configurations exactly. It also evaluates 11 new compact adjacent layouts, checking actual scalar decoding and the exact Q^k difference-count lower bound. Total Python mixed edges 1223189. Source and output blob hashes 6c5812d67921343436e8b4d5ae010cfcabe6eb81 and 0790cba814766d44115a81e892371b947e991d8b exactly match the executed files. The 11 compact configurations are not separately replayed in another language.

At d=1,k=5,n=243: actual K=7719 AP/compact, 9787 jitter and 12499 Sidon; every pin has >=6 equal-distance targets, max designated fiber 11. At d=1,k=6,n=729 compact: actual K=54354, exact difference polynomials 153114, min designated 7, max designated 13, max of all pinned fibers 14, gcd one. All 37 cases have raw subperiod radius. For every tested case the designated label has exactly the combinatorially guaranteed multiplicity at every pin (no extra witnesses observed). This last equality is experimental only. No improvement over optimal grid palettes, and the compact full family is rigorously ruled out at fixed d.

Ordinary proof review and separate implementation by same worker, not external review. The present continuation's elementary Lean interfaces are staged but uncompiled. No official checker root acceptance, no submission. Preserve the fixed-proportion epsilon/H criterion.

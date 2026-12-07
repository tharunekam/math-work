# A leading-coefficient exclusion for rational output indices

Let \(S\in\mathbb Q[X]\) have positive degree \(e\) and positive leading coefficient \(\alpha\). Remove factors 2 and 5 from the denominator of \(\alpha\) in lowest terms, leaving \(q\). **If \(2\le q\le1000\) and \(q\notin\{3,11,33\}\), the word for \(T_{S(10^k)}\) has no ordinary decimal preimage for all sufficiently large \(k\) with \(S(10^k)\) a nonnegative integer.** Hence only finitely many triangular inputs produce these outputs. The lower coefficients are arbitrary rational numbers. The case \(q=1\) is outside this periodic-digit test. The three remaining denominators are necessary possibilities within the specified range. The test does not establish an infinite triangular family for any of them.

In fact the same leading-digit restriction holds for any sequence of nonnegative integers \(n_i\) and unbounded increasing integers \(t_i\) with \(n_i/10^{t_i}\to\alpha\). Then \(T_{n_i}/10^{2t_i}\to\alpha^2/2\). The latter has a nonterminating decimal expansion when \(q>1\). Therefore every fixed finite prefix of its significant digits occurs unchanged at the start of \(T_{n_i}\) for all sufficiently large \(i\): after rescaling to a fixed digit width, the limit lies strictly between adjacent decimal endpoints. The polynomial statement specializes \(t_i=ek\). Finiteness for triangular inputs on finitely many exceptional exponents is the fixed-output theorem. [Fixed-output theorem](AFFINE_OUTPUT.md#the-square-condition-along-decimal-powers)

## Denominator seven without a computer

For \(q=7\) a suitable power of ten times \(\alpha^2/2\) is \(u/49\) with \(7\nmid u\). Multiplying by that power merely shifts the decimal point. The order of ten modulo 7 is six and \(10^6\equiv8=1+7\bmod49\). If \(10^{6t}\equiv1\bmod49\), the binomial theorem forces \(7\mid t\). Hence the order is \(42=\varphi(49)\). Every unit numerator gives a cyclic rotation of the repeating digit word of \(1/49\). Its word, including the initial zero, is
\[
                    020408163265306122448979591836734693877551 .
\]
It contains 979. In any decimal difference word a 9-step joins input digits 0 and 9. A following step of length 7 reaches 7 or 2, neither of which can take a 9-step. More generally \(9d9\) is impossible for \(1\le d\le8\). Every rotation of the repeating expansion contains the same finite forbidden word after sufficiently many digits. Thus no choice of lower coefficients can restore a decimal preimage at large exponents.

## A finite test for every \(q>1\) prime to ten

Choose a nonnegative integer \(h\) clearing the terminating factors of the denominator of \(\alpha^2/2\). Then \(10^h\alpha^2/2=u/q^2\) with \(u\) an integer prime to \(q\). The fractional digits come from the unit residues \(r\bmod q^2\) by long division. Emit \(\lfloor10r/q^2\rfloor\), replace \(r\) by \(10r\bmod q^2\). The map permutes the units. Each orbit gives a periodic digit word. Different starting points in one orbit give its rotations.

For an ordinary difference digit \(d\), retain every next input digit \(y\) for which some retained \(x\) satisfies \(|y-x|=d\). Testing all ten initial input digits gives a necessary condition for every substring of a physical output. For a fixed period \(w\), let the directed graph on these ten digits record complete walks through \(w\). If ten successive whole periods can be read starting from some digit, the walk in this graph uses ten edges, hence repeats a vertex. Repeating the intervening cycle allows arbitrarily long runs. Conversely a cycle makes arbitrarily long runs possible. This establishes a terminating test for whether the doubly unbounded repetition contains a forbidden finite factor. The result is invariant under rotation: a periodic walk can be shifted, and any forbidden factor in an infinite repetition also occurs in every rotated repetition. A positive cycle speaks only to the repeating word. A different initial prefix or another coefficient may impose additional conditions.

For every orbit the script first looks for \(9d9,\ 1\le d\le8\), allowing the triple to cross a period boundary. In the remaining orbits it reads at most ten full periods. Each rejection has a finite prefix certificate, independently tested by enumerating all actual decimal digit transitions. Each survivor is checked for a ten-period path by both methods. The check that the sum of orbit lengths is \(q\varphi(q)\) establishes complete unit coverage at each fixed denominator.

| Quantity for \(2\le q\le1000,\ (q,10)=1\) | Count |
| --- | ---: |
| Denominators | 399 |
| Numerator rotation orbits | 8,455 |
| Orbits with forbidden \(9d9\) | 8,217 |
| Further orbits with an impossible finite prefix | 222 |
| Orbits with a periodic ordinary input walk | 16 |

The surviving orbit representatives, chosen as the smallest residue in each orbit, are listed below.

| \(q\) | Representatives modulo \(q^2\) |
| ---: | --- |
| 3 | 1, 2, 4, 5, 7, 8 |
| 11 | 1, 2, 4 |
| 33 | 37, 47, 49, 58, 68, 79, 89 |

Only three of the seven viable orbits at q=33 can be obtained from an actual squared leading coefficient. These are 47, 68 and 89. Indeed modulo three a unit square divided by two is 2, and multiplying by ten preserves that residue. The other four representatives are 1 modulo three. The choices \(\alpha=7/33,35/33,14/33\) reach the three listed orbits, respectively. At q=3 the analogous necessary classes are 2, 5 and 8. W870 independently replayed all 112,441,500 unit residues and their 8,455 orbits by iterating the digit mask until stabilization or exhaustion, with no forbidden-triple shortcut. All sixteen representatives matched.

The range is finite and explicit. The elementary criterion itself applies without a denominator bound. The executable uses exact integer long division throughout. At the stated limit its largest modulus is at most \(10^6\). [Standalone replay](rational-output-leading.mjs) · [Numerical receipt](rational-output-leading-1000.json)

W109 previously studied the language of physical decimal difference words and used it to bound the population of triangular output indices. W125 studied stabilization of leading digits and screened rational leading coefficients of prescribed polynomial **inputs** for triangular transformed values. The present calculation applies the difference-word test directly to the leading digits of prescribed triangular **outputs**, without a formula for their preimages. The specialized results at denominators three and eleven supply further restrictions on triangular preimages in some physically viable orbits. These are ordinary proofs and exact finite checks. [W109's output-index digit language](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w109/runs/a087597/digit-language/OUTPUT_INDICES.md) · [W125's leading-digit stabilization](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w125/polynomial/LEADING_DIGITS.md) · [W125's bounded input-denominator screen](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w125/polynomial/spectrum/README.md) · [Denominator three](DENOMINATOR_NINE_OUTPUT.md) · [Denominator eleven](DENOMINATOR_ELEVEN_INDICES.md)

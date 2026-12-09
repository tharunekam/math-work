# A087597 construction results

The question remains whether infinitely many triangular numbers \(m\) have triangular adjacent-digit difference \(D(m)\). This checkpoint rules out a particular iteration and excludes two specified regions of a quartic polynomial construction. It also gives necessary divisibility bounds for a broader class of polynomial constructions. The preceding research archive contains the complete cubic, quintic and quartic-output exclusions within its strict denominator-three plateau hypotheses. [Original question](https://oeis.org/A087597) · [Previous frontier](FRONTIER.md) · [Previous archive merge](frontier-publication-receipt.json)

## An obstruction to two successive odd-width lifts

For an odd-width triangular input \(m\), take the positive centered root \(x^2=8m+1\), the decimal power \(q=10^{\operatorname{width}(m)}\) and either sign \(s\). Replace \(x\) by \((2q^2+4q)/3+sx\) and form the triangular input from its square. For every sufficiently large initial odd width, applying this rule twice gives a second input whose adjacent difference is nontriangular. The starting input can be any triangular number of that width, and each sign can be chosen independently. The proof places 80 times the candidate positive square root at an odd integer plus a uniformly vanishing error. This excludes all modular square-root branches, including singular roots at five. [Two-step proof](variable-width-mixed/complete-lift-obstruction.md) · [Independent review](independent/complete-lift-review.md)

The exact checker tested 72 steps on twelve paths from three initial triangular indices. The strict approximation bound passed in 0 of 12 cases at current width 3, 1 of 12 at width 11, and all 48 cases at the four larger sampled widths. The asymptotic proof supplies no explicit universal cutoff. [Comparison program](variable-width-mixed/check_lattice.py) · [Complete results](variable-width-mixed/check-lattice-results.json)

## Coefficient bounds for plateau constructions

Suppose an exact strict plateau uses triangular input index \(P(10^k)/3\) and polynomial output index \(S(10^k)\). Let \(d=\deg P>0\), \(a=[X^d]P\), and let \(P_i,S_i\) be the coefficients of degree \(i\). For each \(0\le\delta\le2\), put
\[
H_\delta=\frac{1}{d}\min\left(v_2(a),v_5(a)+\frac{1+\delta}{2}\right).
\]
Then
\[
\begin{aligned}
v_2(P_i)&\ge iH_\delta,& v_5(P_i)&\ge iH_\delta-(1+\delta)/2,\\
v_2(S_i)&\ge iH_\delta-1/2,& v_5(S_i)&\ge iH_\delta-1-\delta/2 .
\end{aligned}
\]
The modulus 20 comparison between a signed decimal word and its unsigned word allows different offsets on the two prime valuations. The equality of their minimizing primes holds for \(\delta<2\). Continuity gives the displayed inequalities at \(\delta=2\), where the minimizing primes themselves can differ. These estimates apply to a hypothetical family at every terminal. [Normalization theorem](fresh-positive/real-weighted-normalization.md) · [Independent proof review](independent/real-weighted-normalization-review.md)

## Two quartic reconstructions

The centered input polynomial is \(R=r_0+r_1X+r_2X^2+r_4X^4\); the output index is \(S=s_0+s_1X+s_2X^2+s_3X^3\). Choose \(r_0>0,s_0\ge0\) and use the primitive decimal normalization. The table describes two separately exhausted regions. Their overlap prevents adding the candidate counts to obtain a number of distinct quartics.

| Reconstruction | Imposed limits | Recorded outcomes |
|---|---|---|
| Fixed terminal and output leading coefficient | All 60 recorded terminal states, with normalized \(1\le s_3\le1000\). The states cover every admissible positive odd \(r_0\le10^8\), hence every \(s_0\le15{,}811{,}387\), and include some larger \(s_0\). | 54,869,316 middle square choices, 26,395 passing the low three-digit filters, 2,473 passing the signed group-five check, zero full identities. |
| Fixed linear input coefficient | Every primitive signed \(r_1\) with \(1\le \lvert r_1\rvert\le6000\), with the terminal, \(s_3\) and all other coefficients unrestricted in this shape. | 100,512 high signed choices, 932,346 central choices, 24,537 positive odd terminal choices, two terminal equalities, zero full identities. |

The terminal construction recovers interior coefficients from a square congruence and checks the signed digit groups against both chosen ends. The fixed-linear construction instead starts with \(E_5=-r_1r_4/4\). Its unsigned word determines the product \(s_2s_3\); factoring that product and applying the middle and terminal equations makes the remaining choices finite for each \(r_1\). Neither completed calculation excludes the entire quartic profile. [Terminal method](fresh-positive/quartic-terminal-construction.md) · [Terminal review and four receipts](independent/quartic-terminal-frontier-review.md) · [Fixed-linear method](fresh-positive/quartic-linear-construction.md) · [Fixed-linear review and four receipts](independent/quartic-linear-review.md)

The registered infinitude statement remains unproved. All arguments and computations here are ordinary mathematics. This checkpoint records no new Lean run, official checker verdict, publisher-ready proof or canonical upstream merge. [Exact new paths](construction-frontier-allowlist.txt) · [Content manifest](construction-frontier-manifest.json)

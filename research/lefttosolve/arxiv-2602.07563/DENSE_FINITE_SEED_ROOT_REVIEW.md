# Root review of the explicit dense finite disk

2026-12-04. Source DENSE_FINITE_COMPLEX_INTERVAL_SEED.md, e5cba4b3d6ea61626a60d299b225b4342bc64280.

The theorem proves nonvanishing of the actual full transform on |u|<=1/20 for every m=n=2k. It is a finite-rank argument and does not infer absence of zeros from a limiting pressure.

Root read the full proof. For a>=b>=0 with r a<=1/5, the derivative in Re u of |1-ua|^2/|1-ub|^2 has the stated nonpositive sign. Its maximum on |u|<=r is therefore the negative-real ratio. Applying it to adjacent K differences gives |z_ij|<=r(w_(j-1)-w_j)/(1-rW): the remaining product denominator is at least 1-r^2 W^2 and cancels the factor 1+rW. Telescoping gives total activity at most 1/4 and the correct covering-l activity.

The induction family admits arbitrary real frozen interval mixtures and nonnegative horizon values. Inserting a label interpolates only its external occupation field. The smaller-system horizon means have positive real parts, so the relative partition modulus is at most one; this proves the new label normalizer and indicator bound without an assumed positive complex measure.

For a horizon, Re q_l>=s_l/(1+r w_l), l w_l/s_l<=2, and |q_l+c|/Re(q_l+c)<=5/sqrt(24). Hence the conditional logarithmic derivative is bounded by R/5. The two integrations by parts are legitimate because the normalized weight decays at least as exp[-(R-p)x]. The first supplies a nonzero denominator, and the second gives |Q E X-1|<=25/(12 sqrt(24))<1/2. Since cos(arg Q)>=sqrt(24)/5, this disk lies strictly in the required half-plane after division by Q. Thus the mutual label/horizon induction closes for all active subsets, including the u=0 case where all nonempty activities vanish.

The final section correctly limits its claim about adjacent-ratio errors. Differentiating that rational recurrence at coherent test inputs gives two derivatives whose sum is one but whose moduli sum to more than one at the supplied nonphysical test value. It rules out a naive independent-disk contraction on a domain containing that input, not the possibility of correlated analytic transport or the matching conjecture itself.

Verdict: PASS as an ordinary finite-board theorem. No new Lean or official verdict is claimed.


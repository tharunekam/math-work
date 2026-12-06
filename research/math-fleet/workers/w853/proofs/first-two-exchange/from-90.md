# Sharper full-path endpoint result for n ≥ 90

The uncapped innermost exchange proof in 8eb33636d9a6e1bd5e7774f009930d6020e4cf3e works for every \(n\ge90\). Only its two grid-sum bounds are sharpened here.

Use grid midpoints \(x_l=(l+1/2)/n\), \(u=(j+1/2)/n\). All true unperturbed distances are still \(|x_i-x_l|\). When the numerator's maximizing endpoint is on the left its distance is \(x_l-1/(2n)\le x_l\), and reflection gives the same bound for the right endpoint. For \(f(x)=x-K|x-u|\), the composite midpoint grid sum divided by \(n\) exceeds \(\int_0^1 f\) by \(K/(4n^2)\): the function is affine except in the single cell centered at \(u\), where the claimed error is the integral of \(K|x-u|\). The positive part \(f_+\) has the same upper error bound. Outside that one cell it is convex or affine within each linear piece of \(f\), so midpoint evaluations there underestimate the integral. In the cell containing \(u\), replacing \(f\) by \(f_+\) can only increase the integral, and \(f(u)=u>0\) leaves the midpoint value unchanged. For \(1-V|x-u|\) and its positive part, the same argument uses \(V/(4n^2)\).

With \(\Gamma=G_{r+1}, K=G_r,V=L_r,N=90\), the full sufficient error terms (in addition to the continuous upper main terms from the original manuscript) are therefore
\[
 \frac{rK}{N}+\frac{\Gamma(K/4+4(1+K))}{N^2},
 \qquad
 \frac{rV}{N}+\frac{\Gamma(V/4+4V)}{N^2}.
\]
The \(r\) missing entries are still filled with weight one, and the symmetric two-band perturbation costs at most the original \(4\Gamma(1+K)/n^2\) or \(4\Gamma V/n^2\). The updated exact constants are
\[
\begin{array}{c|rrrrrrrr}
r&1&2&3&4&5&6&7&8\\\hline
G_r&3.29&3.46&3.66&3.92&4.30&5.03&6.87&13.33\\
L_r&5.96&6.30&6.70&7.18&7.88&9.15&12.19&-
\end{array}
\]
With these values, the retained rank-eight insertion step, all fourteen cofactor-ratio/sum inequalities, and all remaining bounds from the earlier proof are checked as exact fractions. The relative integrated loss is less than \(0.785<4/5\), so the comparison is strictly positive at every order \(n\ge90\).

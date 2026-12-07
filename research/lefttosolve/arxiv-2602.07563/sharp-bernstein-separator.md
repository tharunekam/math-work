# An elementary finite separator for the optimal rank-four disk

Let \(N(m,n,z)\) be the integer numerator derived from the rank-four recurrence, and put \(u=4z/(mn)\). For all real \(m,n\ge4\), its optimal common open disk has radius \(r_*\), the unique root in \([430/400,431/400]\) of
$$
 p(r)=864-3048r+4380r^2-3307r^3+1404r^4-324r^5+32r^6 .
$$
In fact **the only zero of any member of this family on or inside the extremal circle occurs at \(m=n=4,\ u=r_*\)**. It is simple. This proof uses the common degree-six separator found for the widened rank-four disk, extended across the entire isolating interval. It requires no Hurwitz determinants or narrow-interval derivative transport. The conclusion concerns the numerator; the square rational matching transform already has a pole at \(u=1\).

## Two changes of variable

For \(t\ge0\), let \(r=(430+431t)/[400(1+t)]\). This parametrizes the interval from \(430/400\) up to the excluded right endpoint \(431/400\). At a fixed such \(r\) and \(|u|\le r\), put
$$
 v=u/r,\qquad w=(2v-1)/(2-v),\qquad v=(1+2w)/(2+w).
$$
The denominators are nonzero in the two unit disks. The identity \(|2-v|^2-|2v-1|^2=3(1-|v|^2)\) shows \(|w|\le1\). Moreover \(w=1\) is equivalent to \(u=r\).

Write \(M=m-4,\ V=n-4\). Substitute \(z=mn(430+431t)(1+2w)/[1600(1+t)(2+w)]\) in \(N\), multiplying by \([1600(1+t)(2+w)]^6/(mn)^4\). The multiplier is nonzero on the domain under consideration. A monomial \(c m^i n^j z^k\) gives exactly
$$
 c\,1600^{6-k}(M+4)^{i+k-4}(V+4)^{j+k-4}
 (430+431t)^k(1+t)^{6-k}(1+2w)^k(2+w)^{6-k}.
$$
The three exponents \(i+k-4,\ j+k-4,\ k\) all lie between zero and six by direct inspection of the recurrence numerator. Thus the transformed polynomial is \(\sum_{A,B=0}^6M^A V^B \sum_{\ell=0}^6 t^\ell q_{AB\ell}(w)\) with every \(q\) of degree at most six.

## Integer checks

For each \(q(w)=\sum_{i=0}^6q_iw^i\) put \(\alpha=\sum_iq_i\), \(b_j=-\sum_{i=j+1}^6q_i\) for \(0\le j\le5\). Then
$$
 q(w)=\alpha+(1-w)\left(b_0+\sum_{j=1}^5b_jw^j\right).
$$
The [reproducible coefficient calculation](check-sharp-separator.py) accumulates the preceding four binomial factors over integers. For all 343 indices \((A,B,\ell)\) it verifies
$$
 \alpha+2b_0-2\sum_{j=1}^5|b_j|
 \ \ge\ 84007693562220000000>0.
$$
For all 336 indices with \(A+B>0\), it also verifies \(\alpha\ge194725201056425743788>0\). These are ordinary monomial coefficients in \(t\), after the positive interval denominators have been cleared. All are checked, including zeros that could otherwise be omitted by a sparse representation.

At \(A=B=0\), the seven \(\alpha\)'s together constitute \(q_{00}(1,t)\), a positive multiple of \([400(1+t)]^6p(r)\). The program verifies this equality in all seven coefficients. Evaluation at the two interval endpoints has opposite signs. Expanding \(-[400(1+t)]^5p'(r)\) gives six strictly positive integer coefficients, of minimum \(68712217387008\). Hence \(p\) has exactly one root \(r_*\) in the interval, it lies in its interior, and its derivative there is nonzero.

## Nonvanishing, with the equality case

Choose the finite \(t_*>0\) corresponding to \(r_*\). At each offset combine its seven rows using the nonnegative weights \(t_*^\ell\). The triangle inequality preserves the strict gap \(\alpha/2+b_0>\sum_{j=1}^5|b_j|\). Its combined \(\alpha\) is positive off \((0,0)\) and zero at \((0,0)\). Combining the offsets with the further nonnegative weights \(M^A V^B\) preserves the strict gap because the constant offset has weight one. The resulting single polynomial \(Q(w)\) thus has the displayed shape with total \(\alpha\ge0\). If \(M>0\) or \(V>0\), the offset \((1,0)\) or \((0,1)\) makes the total \(\alpha\) strictly positive.

For \(|w|\le1,\ w\ne1\), one has \(\Re(1-w)^{-1}\ge1/2\); this follows from \(2(1-\Re w)-|1-w|^2=1-|w|^2\ge0\). Therefore
$$
 \Re\frac{Q(w)}{1-w}
 \ge\frac{\alpha}{2}+b_0-\sum_{j=1}^5|b_j|>0.
$$
This includes the square, where \(\alpha=0\). At \(w=1\) the value is exactly \(\alpha\), which can vanish only at the square. Undoing the two changes of variable proves the boundary characterization and the optimality of the radius. Simplicity follows from the nonzero derivative of the square sextic and the nonzero normalizations. This is an exact ordinary certificate; the generic Lean separator and the separate fixed-radius numerical table have their own compilation scopes.

# Zero-free strips near the first pole for partial and saturated rectangles

Use the normalized variable \(u=kz/(mn)\). The first pole is \(u=1\). All dimensions below are positive integers with \(k\ge2\). The proofs use the positive trajectory representation of the W08 death queue and the W24 saturated residual chain. They apply a phase bound only in the stated regions; individual paths can surround the origin outside them.

## Both sides have unmatched vertices

Suppose \(m,n>k\), and let \(H_j=\sum_{\ell=1}^j1/\ell\). The recurrence numerator has no zero anywhere in the half-strip
\[
 \Re u\le1,\qquad |\Im u|<
 \frac{\pi}{2\left(\frac{m}{m-k}+\frac{n}{n-k}\right)(kH_{k-1}-k+1)} .
\]
When \(m-k,n-k\) are fixed and positive this has width of order \(1/(k^2\log k)\). The statement includes the numerator at the pole itself. For \(\Re u<1\) it applies directly to the matching MGF.

At row \(i\) and death count \(d\) the holding factor is \((1-u\alpha_{i,d})^{-1}\), with
\[
 \alpha_{i,d}=\frac{mn(i-d)}{k(n-k+i)(m-d)},\qquad 0\le d\le i\le k.
\]
Conditional on a path these factors multiply, and the unconditional transform is a positive weighted sum. For given \(d\) the scale increases with \(i\); for given \(i\) it decreases with \(d\). A row begins with \(d\le i-1\), hence its first holding scale is between \(\alpha_{i,i-1}\) and \(\alpha_{i,0}\). Every additional holding in that row follows a death. Its new index \(d\ge1\) is distinct across the entire trajectory, and its scale is at most \(\alpha_{k,d}\). The \(d=k\) scale is zero.

By conjugation take \(y=\Im u\ge0\). For \(x=\Re u\le1\) and \(u\ne1\), let \(\theta(a)\) be the continuous nonnegative argument of \((1-ua)^{-1}\) for \(a\in[0,1]\). It is increasing in \(a\) (constant zero when \(y=0,x<1\)). All unwrapped path arguments lie between
\[
 \sum_{i=1}^k\theta(\alpha_{i,i-1})\quad\hbox{and}\quad
 \sum_{i=1}^k\theta(\alpha_{i,0})+\sum_{d=1}^{k-1}\theta(\alpha_{k,d}).
\]
Both bounds are attained. At each row the newly born particle can die immediately, reaching zero reward before the next stage. Conversely every death can be deferred until the last stage, followed by successive deaths there. All required finite rate comparisons have positive probabilities. Thus whenever the difference between those two bounds is less than \(\pi\), rotating to the middle of the resulting sector gives strictly positive real part for every path, hence a nonzero transform.

For the half-strip, retain the upper bound alone. The unique maximal first scale is \(\alpha_{k,0}=1\), with \(\theta(1)\le\pi/2\). Every other \(\theta(a)\le y\,a/(1-a)\). The nonmaximal upper path slopes sum to
\[
 \sum_{i=1}^{k-1}\frac{ni}{(n-k)(k-i)}
 +\sum_{d=1}^{k-1}\frac{m(k-d)}{d(m-k)}
 =\left(\frac n{n-k}+\frac m{m-k}\right)(kH_{k-1}-k+1).
\]
This proves the displayed strip. At \(u=1\) exactly one denominator factor vanishes; paths visiting its holding state have strictly positive first-pole coefficient after multiplication by \(1-u\). Other paths contribute zero to that coefficient, proving the numerator is nonzero there as well.

## One side is saturated

Now let \(n=k<m\), \(g=m-k>0\). The independent column-minimum decomposition gives \(mC=G+D\), with \(G\) independent Gamma of shape \(k\), rate one, and \(D\) distributed by the W24 pending-particle chain. Removing the \((1-u)^{-k}\) factor leaves \(R(u)=\mathbb E e^{uD}\). With \(s\) original and \(h\) pending particles, \(0\le h\le k-s\), the holding scale is \(\alpha=mh/[(m-s)(s+h)]\). At the tilt \(u=1\) its slope is
\[
 \beta_{s,h}=\alpha/(1-\alpha)=\frac{mh}{s(m-s-h)}.
\]
Let \(\beta_*=m(k-1)/g\), and
\[
 B=\sum_{s=2}^{k-1}\frac{m(k-s)}{gs}
    +\sum_{e=0}^{k-2}\frac{m(k-1-e)}{g+e}.
\]
Then the recurrence numerator is zero-free throughout
\[
  \beta_*(\Re u-1)_+ +(B/\pi)|\Im u|<1.
\]
In particular it is zero-free in the full open disk about \(u=1\) of radius \((\beta_*^2+(B/\pi)^2)^{-1/2}\); for fixed \(g\) that radius has order \(1/(k^2\log k)\). The analogous transposed case follows immediately.

To verify the bound, assign each holding interval ending with an original departure at \(s\ge2\) to that \(s\), giving slope at most \(m(k-s)/(gs)\). The scalar \(e=k-s-h\) never decreases: a pending death increments it and an original departure creates at most one new pending particle. Charge each pending death, and the final original departure if its reward is positive, to its pre-event \(e\). These charges are distinct and lie in \(0,\ldots,k-2\). Each contributes at most \(m(k-1-e)/(g+e)\), since \(s\ge1\). This proves that the sum of slopes on every path is at most \(B\) and the largest individual slope is \(\beta_*\). In fact this entire upper list is attained by always making one birth and losing no pending particles until \(s=1\), then allowing every pending clock to ring first. Making no births realizes the zero phase. The same assignment therefore gives the exact extremes for the unwrapped sum of any increasing nonnegative phase function of the individual slopes that vanishes at slope zero.

For \(x=\Re u\) satisfying \((x-1)_+\beta_*<1\), the tilt at \(x\) is finite and positive. Each holding's phase magnitude is at most \(|\Im u|\beta_{s,h}/(1-(x-1)_+\beta_*)\). The displayed condition bounds every total phase by a number strictly less than \(\pi\). Positive mixing of the paths proves \(R(u)\ne0\). The independent Gamma factor gives the result for the continued numerator, including \(u=1\) where \(R(1)>0\). Every nonmaximal pole candidate of the original saturated denominator has location at least \(1+1/\beta_*\): its inverse excess at \(i,d\ge1\) is \(m(i-d)/[d(m-i)]\le m(k-1)/(m-k)\), and the \(d=0\) terms supply precisely the Gamma pole. Thus a zero from a canceled numerator factor cannot occur in the indicated open region.

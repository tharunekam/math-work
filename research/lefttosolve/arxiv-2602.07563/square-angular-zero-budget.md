# Only order k square zeros can approach the pole within a fixed cone

For every integer square \(m=n=k\ge2\), let \(P(u)\) be the true cleared
matching numerator in the normalized variable \(u=z/k\). Counting its
zeros with multiplicity,
\[
 \sum_{P(u)=0,\, |u|\le1}
   \left(\frac{\Re(1-u)}{|1-u|}\right)^2
 \;\le\; \frac{16}{\log(5/2)}\,[k+(2k-1)\log4].
\tag{1}
\]
There is no zero at \(u=1\). In particular, for each \(0<\eta\le1\), the
*entire* closed conjectured disk subject to
\(\Re(1-u)\ge\eta |1-u|\) contains at most \(O(k/\eta^2)\) zeros,
including arbitrarily small distances from one. More sharply, writing \(v_u=\Re(1-u)/|1-u|\), one has
\(\sum_{v_u\ge\eta}v_u=O(k\log(8/\eta))\), hence at most
\(O(k\log(8/\eta)/\eta)\) such zeros, and
\(\sum v_u^{1+\epsilon}=O_\epsilon(k)\) for every \(\epsilon>0\). No aspect-ratio gap and
no cutoff in that distance is needed. Compared with the [uniform
unweighted closed-disk bound](dyadic-closed-disk-zero-count.md), this
rules out any logarithmic excess in a fixed nontangential cone at the
square pole. It does not rule out individual zeros there or control a
possible excess along tangential approaches.

## A zero budget for positive Laplace transforms with an atom

Let \(X\ge0\) have a probability distribution with \(p=\Pr(X=0)>0\).
For \(f(z)=E\exp(-zX)\), its zeros in the open right half-plane satisfy
\[
  \sum_{f(\xi)=0,\,\Re\xi>0}
        \frac{(\Re\xi)^2}{|\xi|^2}
    \le \frac4{\log(5/2)}\log(1/p).
\tag{2}
\]
Repeated zeros count with their multiplicities. For \(r>0\) put \(a=r/4\).
The function \(f(z)/f(a)\) is holomorphic and bounded in modulus by one
in \(\Re z>a\). For any finite list of its zeros there, dividing by their
half-plane Blaschke factors leaves a function bounded by one. This is
Schwarz's lemma after sending the selected zero to the origin of a disk,
iterated. Evaluating at the real point \(r\), where \(f(r)>0\), gives
\[
 \sum_{\Re\xi>a}
 \frac12\log\left(1+
    \frac{4(r-a)(\Re\xi-a)}{|r-\xi|^2}\right)
 \le \log f(r/4)-\log f(r)
\]
for every finite sublist in the sum. For \(\xi=x+iy\), retain only
\(x\le r\le2x\). On that interval \(x-a\ge x/2\),
\(r-a\ge3x/4\), and \(|r-\xi|^2\le x^2+y^2\). By concavity,
\(\log(1+3v/2)\ge v\log(5/2)\) for \(0\le v\le1\). Thus this zero
contributes at least \(\tfrac12\log(5/2)x^2/|\xi|^2\) throughout a
logarithmic interval of length \(\log2\).

Integrate the bound against \(dr/r\). In the variable \(s=\log r\),
\(g(s)=\log f(e^s)\) is decreasing, with endpoint limits \(0\) and
\(\log p\). Hence the integral of \(g(s-\log4)-g(s)\) is
\((\log4)\log(1/p)\): integrate over a finite interval and take the
limits of the two end strips. This proves (2) for every finite sublist
and then, by increasing limits, for the complete zero multiset. An atom
and positive Laplace representation are the only distributional inputs.

## Sharpen the angular dependence

The same shifted half-plane estimate gives an endpoint truncation. Write
\(v_\xi=\Re\xi/|\xi|\), fix \(0<\delta\le1\), and take \(a=\delta r/4\).
For \(v_\xi\ge\delta\) and \(|\xi|\le r\le2|\xi|\) we have
\(x-a\ge x/2\), \(r-a\ge3r/4\), and \(|r-\xi|^2\le5|\xi|^2\).
The same logarithmic kernel is at least
\(\tfrac12 \log(1+3v_\xi/10)\ge \tfrac12\log(13/10)v_\xi\).
The logarithmic integral on its upper-bound side is now
\(\log(4/\delta)\log(1/p)\). Therefore, with
\(C=2/[\log2\log(13/10)]\),
\[
 \sum_{v_\xi\ge\delta}v_\xi\le C\log(4/\delta)\log(1/p),\qquad
 \sum_{\Re\xi>0} v_\xi^{1+\epsilon}
 \le C(\log4+1/\epsilon)\log(1/p).
\]
The second follows by integrating the first against
\(\epsilon\delta^{\epsilon-1}\,d\delta\) on \((0,1)\).

The truncation cannot be dropped for general positive laws: mass \(1/4\)
at zero and \(3/4\) at one gives zeros \(\log3+(2j+1)\pi i\), whose
first angular weights have a divergent harmonic sum. Even within finite
positive mixtures of exponential holdings there is no first-power bound
depending only on the atom. The functions
\(f_l(z)=1/4+(3/4)(1+z/l)^{-l}\) have zeros
\(l(\exp[(\log3+(2j+1)\pi i)/l]-1)\). For
\(0\le j\le c\sqrt l\), with a sufficiently small fixed \(c>0\) and
large \(l\), their real parts exceed \((\log3)/2\) and stay bounded,
and their imaginary parts have modulus \(O(j+1)\). These inequalities
follow from \(\cos t\ge1-t^2/2\), \(|\sin t|\le|t|\), and the Taylor
expansion of \(e^{(\log3)/l}\). Thus even finite rational examples have
first angular sums at least a constant times \(\log l\) for the same atom.
These are obstructions for generic laws, not square matching counterexamples.

### Exact threshold for general angular weights

In fact the preceding truncated estimate gives a necessary and sufficient
criterion for a bound uniform in all positive laws with an atom. Let
\(h:[0,1]\to[0,\infty)\) be continuous, nondecreasing, with \(h(0)=0\).
Integrating \(\sum_{v_\xi\ge\delta}v_\xi\) against the Stieltjes
measure \(dh(\delta)\) and exchanging nonnegative integrals gives
\[
 \sum_{\Re\xi>0} v_\xi h(v_\xi)
 \le C\log(1/p)\left[(\log4)h(1)+\int_0^1h(t)\frac{dt}{t}\right].
\]
Here \(\log(1/\delta)=\int_\delta^1dt/t\).
Conversely if this last integral diverges, the two-atom law above has an
infinite sum: for all large \(j\), \(v_j\ge c/j\), and
\(\sum_j j^{-1} h(c/j)\) diverges by comparison with the integral after
the change of variable \(t=c/x\). Even the finite rational Erlang
examples have no uniform bound for such a gauge because the lower
estimate \(v_j\ge c'/(j+1)\) holds up to \(c\sqrt l\).
Thus the Dini integral here is the exact threshold for generic positive
laws, including uniform estimates for finite holding mixtures.

For the square zeros the same layer argument applied to the estimated
\(\sum_{v_u\ge\delta}v_u\) gives \(O_h(k)\) for every Dini gauge.
For example the sum of \(v_u/(1+\log(1/v_u))^{1+\epsilon}\) is
\(O_\epsilon(k)\) for every \(\epsilon>0\). The generic obstruction to
weaker gauges does not imply any matching-specific lower bound.

## Apply the budget to the actual square queue

Use the [positive complementary Cayley law](independent-review/SQUARE_CAYLEY_COMPLEMENT_OBSTRUCTIONS.md).
With \(L=2k-1\), its random variable \(T\ge0\) has
\(f(t)=E e^{-tT}=(1+t)^{-L} F(t/(1+t))\), where \(F(u)\) is the actual
matching transform. The atom is \(p_0=(k-1)!/k^{k-1}\): it is the
no-early-death path on which every holding has full cost scale one.
On every other path at least one complementary exponential scale is
positive, so it contributes no atom. The earlier [square terminal
identity](square-terminal.md) also identifies the pole coefficient as
\(p_0>0\). Each of the \(L\) complementary scales belongs to \([0,1]\).
Consequently \(f(-3/4)\le4^L\), and
\(\log(1/p_0)=\sum_{i=1}^{k-1}\log(k/i)\le\int_0^k\log(k/x)\,dx=k\).

Tilt the law by \(e^{3T/4}/f(-3/4)\). Its atom is \(p_0/f(-3/4)\);
its Laplace transform is \(f(\xi-3/4)/f(-3/4)\). For any numerator zero
\(|u|\le1,\ u\ne1\), the original denominator is nonzero: all poles are
positive real and at least one, and only one is in that closed disk.
Put \(w=(1-u)^{-1}\). Then \(\Re w\ge1/2\) and \(\xi=w-1/4\) is a zero
of the tilted Laplace transform, with unchanged multiplicity because
the Möbius change of variable has a nonzero derivative. Moreover
\[
  \Re \xi\ge\tfrac12\Re w,\quad |\xi|\le|w|,\qquad
  \frac{\Re w}{|w|}=\frac{\Re(1-u)}{|1-u|}.
\]
Summing and applying (2) with
\(\log[f(-3/4)/p_0]\le k+L\log4\) proves (1). The inequality \(v_\xi\ge v_u/2\) transfers the sharper
truncated and powered estimates as well. The positive coefficient
of the full pole gives no numerator zero at its location, even before
common-factor cancellation.

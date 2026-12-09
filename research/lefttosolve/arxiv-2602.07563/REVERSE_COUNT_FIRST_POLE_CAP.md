# An inverse-rank cap at the first pole of asymmetric rectangles

Let the integer dimensions satisfy \(m>n\ge k\ge2\). Write \(c=n/k\), \(\theta=n/m\), \(\eta=1-\theta\), and \(u=kz/(mn)\). The physical natural numerator \(P(u)\), including all its factors before rational cancellation, is nonzero in the full closed complex disk
\[
                         n|1-u|\le \eta^2/20.                 \tag{1}
\]
The dimensions can be transposed. In particular, with \(n/k\) bounded above and \(n/m\) bounded away from one, the radius is of order \(1/k\), including the saturated case \(n=k\). The physical transform is zero-free on the intersection with \(|u|<1\). At the first pole and elsewhere outside that domain, the assertion concerns the numerator and a continued normalized transform. The result does not cover the equal-dimension case.

## Reverse counts and the reference

Put \(b=n-k\), \(v=cu\), \(w=v-\theta\), and \(\lambda_s=b+s(1-v)\). Let \(A_s=cs/(b+s)\) and \(x_s=1-A_su\). The established normalized queue has \(Q_{s,0}=1\). Its divided entries \(q_{s,j}=Q_{s,j}/\binom{s}{j}\) satisfy for \(j\ge1\)
\[
 D_{s,j}q_{s,j}
 =\lambda_s(1-j/s)q_{s-1,j}+(b+s)(j/m)q_{s,j-1},
 \qquad D_{s,j}=\lambda_s+j[v-(b+s)/m].                    \tag{2}
\]
The first term at \(j=s\) is zero. This follows by multiplying the physical normalized pivot by \(b+s\) and using \((b+s)x_s=\lambda_s\). Write \(Z_{s,d}=\sum_{j=0}^d\binom dj q_{s,j}\). The physical transform satisfies
\[
 F/H_0=Z_{k,k},\qquad
 H_0=\prod_{s=1}^k [(1-s/m)/(1-A_su)].
\]
This identity is initially rational at regular values. Equation (2) with the binomial theorem gives \(Z_{s,0}=1\) and
\[
 D_{s,d}Z_{s,d}
 =\lambda_s[(1-d/s)Z_{s-1,d}+(d/s)Z_{s-1,d-1}]+v d Z_{s,d-1}. \tag{3}
\]
Indeed, the binomial transform of \(j q_{s,j}\) is \(d(Z_{s,d}-Z_{s,d-1})\), and that of \(j q_{s,j-1}\) is \(dZ_{s,d-1}\). The preceding-row binomial transform splits by whether a uniform label among \(s\) belongs to the distinguished \(d\)-set. This polynomial calculation also proves (3) at \(b=0\).

Set \(a=n|1-u|\), \(B=b/k=c-1\), \(e=k-s\), and \(z_0=v/w\). Then
\[
 \lambda_s=Be+(s/k)n(1-u),\qquad
 D_{s,d}=\lambda_s+d(w+e/m).                                  \tag{4}
\]
In (1), \(v,w\ne0\), \(\Re v\ge c-a/k>\theta/2\), hence \(|w/v|\le1\). Also \(\Re w\ge c-\theta-a/k=B+\eta-a/k\) and \(\Re\lambda_s\ge-a\), so all pivots with \(d\ge1\) have strictly positive real part. Candidate zeros of the factors \(1-A_su\) do not enter (2) or (3).

Divide (3) by \(z_0^d\), and put \(R_{s,d}=Z_{s,d}/z_0^d\), with \(R_{s,0}=1\). Its three coefficients for jumps to \((s-1,d),(s-1,d-1),(s,d-1)\) are
\[
 \lambda_s(1-d/s),\qquad \lambda_s(d/s)(w/v),\qquad w d.
\]
Their sum minus \(D_{s,d}\) is the residual
\[
 h_{s,d}=-ed/m-\lambda_s(d/s)\theta/v.                         \tag{5}
\]
Thus \(R-1\) obeys the corresponding inhomogeneous recurrence with source \(h\) and zero boundary at \(d=0\).

## A real process bounds the complex error

Start \(k\) labels, each bearing a U clock and a V clock. With \(s>0\) U labels present, a U event at total rate \(|\lambda_s|\) deletes a uniformly chosen U label. Each label's V lifetime is an independent exponential of rate \(|w|\), independently of the entire U process. Let \(d(t)\) count U labels whose V lifetime has not ended. Ignore V deaths on labels already gone. This gives total jump rates
\[
 |\lambda_s|(1-d/s),\quad |\lambda_s|d/s,\quad |w|d.
\]
Extend the U process after \(d=0\) if necessary, stopping it at \(s=0\). Define \(d/s=0\) when \(s=0\).

Unroll the inhomogeneous recurrence by \(D_{s,d}^{-1}=\int_0^\infty e^{-D_{s,d}t}dt\) at \(d>0\). Every path contains at most \(2k\) jumps. The absolute jump coefficients are bounded by the displayed real rates because \(|w/v|\le1\). The difference between the real total rate and \(\Re D_{s,d}\) is bounded by \(4a\), since
\[
 |\lambda_s|-\Re\lambda_s\le2a,\qquad
 d(|w|-\Re w)\le2da/k\le2a,\qquad ed/m\ge0.
\]
These use (4) and the distances of \(w,\lambda_s\) from the nonnegative real numbers \(c-\theta,Be\). Comparison of each holding density with the real path density, including the last holding before the source, therefore gives
\[
 |R_{k,k}-1|\le \int_0^\infty e^{4at}\,\mathbb E|h_{s(t),d(t)}|\,dt. \tag{6}
\]
Take \(h=0\) at \(d=0\). This is a direct absolute comparison of finite triangular path sums and uses no putative logarithm or nonvanishing assumption.

The stopped birth count \(e=k-s\) has intensity at most \(a+Be\). Its mean starts at zero, so \(\mathbb E e(t)\le at e^{Bt}\) and \(\mathbb E[|\lambda_s|1_{s>0}]\le a e^{Bt}\). For the latter, integrate the mean inequality to obtain \(\mathbb E e\le a(e^{Bt}-1)/B\) when \(B>0\), and use \(|\lambda_s|\le a\) for \(B=0\). Conditional on the U history, \(d\sim\mathrm{Binomial}(s,e^{-|w|t})\). This retains the time attenuation of the actual tagged population. Consequently (5) gives
\[
 \mathbb E|h|\le a e^{(B-|w|)t}\left[(k/m)t+\theta/|v|\right].
\]
As \(\theta/|v|\le2k/m\) and \(\rho=|w|-B-4a\ge\eta-5a\ge3\eta/4\), integration in (6) yields
\[
 \left|\frac{F}{H_0z_0^k}-1\right|
 \le \frac{ak}m(\rho^{-2}+2\rho^{-1})\le \frac29\frac{k}{m}<1.     \tag{7}
\]
Here \(F/H_0\) denotes its holomorphic continuation from (3).

Finally the natural numerator is \(Z_{k,k}\prod_s(1-s/m)\) times the product of all \(1-c_{s,d}u\) for \(1\le d<s\le k\), where \(c_{s,d}=mn(s-d)/[k(b+s)(m-d)]\). Each such factor equals \(D_{s,d}/[(b+s)(1-d/m)]\). Equations (4) and (7) therefore prove the full numerator assertion at every point of (1).

The exact companion script checks the physical event-flow value against the reverse transform, checks (2), (3) and (5) on the full triangle, and checks the complex margin at rational points including both real sides of the first pole. These computations corroborate the formulas; the disk follows from (6)–(7).

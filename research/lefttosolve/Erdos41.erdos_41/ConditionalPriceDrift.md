# Conditional drift and upward price crossings at logarithmic rank

Use the cubic-bound notation of [PriceVariationEscapeMass.md](PriceVariationEscapeMass.md).
Thus \(b_i=a_i/i^3\in[0,D]\), \(d_i=(a_{i+1}-a_i)/i^2\ge0\),
\(v_i=i(b_{i+1}-b_i)\), and \(\kappa=1/(486\cdot168\cdot246\log64)\).
Take any moving rank intervals \([M,N)\) with \(W=\log(N/M)\to\infty\).
For every subsequential weak limit \(\lambda\) of the ordinary
logarithmic-rank measures
\[
 \frac1W\sum_{M\le i<N}\frac1i\,\delta_{(b_i,d_i)}
\]
the following inequalities hold:
\[
 \mathbb E_{\lambda}[d\mid b]\le3b\quad\lambda_b\text{-almost everywhere},
 \qquad \int (3b-d)\,d\lambda\ge\kappa. \tag{1}
\]
In particular, the logarithmic-rank limit of the actual price slope has
strictly negative mean. Its gap relative to zero is exactly the first
moment lost to unbounded positive slopes. The untruncated weighted
average of \(v_i\) itself always tends to zero by telescoping.

## A measure identity for the escaped upward crossings

Include both endpoints of an increment in the sampling space
\([0,D]^2\times[0,\infty]\), where the last coordinate is the normalized
gap. Write \(\lambda_{M,N}\) for its ordinary logarithmic-rank measure,
with points \((b_i,b_{i+1},d_i)\). The weight \(W^{-1}\sum 1/i\) tends
to one. Its limiting probability is supported on \(b'=b\) and \(d<\infty\).
Indeed \(\sum d_i/i\) per dyadic block is at most \(8D\), which gives
tightness in finite \(d\) by Markov. Positive price variation in any
dyadic block is at most \(8D\), and negative variation is at most \(9D\)
by telescoping. Hence
\[
 W^{-1}\sum_{i=M}^{N-1}|b_{i+1}-b_i|/i\le
 17D W^{-1}\sum_{r\ge0}2^{-r}\longrightarrow0.
\]
One can thus identify the ordinary limit with \(\lambda(db,dd)\)
on the diagonal.

After taking a further subsequence, let \(\Theta^+\) and \(\Theta^-\) be
the limits on the same space with weights
\((v_i)_+/(iW)\) and \((-v_i)_+/(iW)\), respectively.
The exact slope identity also reads
\[
 v_i=d_i-(3+3/i+1/i^2)b_{i+1}.
\]
On finite \(d\) the two limit measures therefore equal
\((d-3b)_+\lambda\) and \((3b-d)_+\lambda\). This follows first against
continuous tests supported on a bounded \(d\)-range: replacing the
coefficient of \(b_{i+1}\) by three costs \(O_D(W^{-1}\sum i^{-2})\),
and the resulting multiplier is continuous and bounded on that range.
Negative slope vanishes whenever \(d_i>7D\), so \(\Theta^-\) has no atom
at infinity. Denote the \(d=\infty\) part of \(\Theta^+\) by
\(\theta(db,db')\). Its mass equals the escaped positive slope mass
in [PriceVariationEscapeMass.md](PriceVariationEscapeMass.md), since
\(d_i\) and \((v_i)_+\) differ by at most \(7D\). In particular its
mass is at least \(\kappa\). It is supported on \(b'\ge b\).

Given a continuous test function \(\varphi\) on \([0,D]\), take a
primitive \(F\). Its secant slope on a price increment is the continuous
function
\[
 H(b,b')=\int_0^1\varphi((1-u)b+u b')\,du .
\]
The exact identity
\(H(b_i,b_{i+1})v_i/i=F(b_{i+1})-F(b_i)\) telescopes to \(O_F(1)\)
on every interval. Taking limits and separating the finite and infinite
parts yields
\[
 \int\varphi(b)(3b-d)\,d\lambda
 =
 \int_{[0,D]^2}\int_0^1\varphi((1-u)b+u b')\,du\,d\theta(b,b'). \tag{2}
\]
The right-hand side distributes each escaped upward increment uniformly
over the segment between its two endpoint prices; a diagonal segment
stays at its point. Thus (2) is an equality of measures on price space.
For nonnegative tests it gives the conditional inequality in (1), and
testing with one identifies the strict mean deficit with
\(\theta([0,D]^2)\).

## Two consequences for the ordinary rank distribution

* Every moving interval has a fixed positive logarithmic density of
  downward price increments. More precisely,
  \[
   \liminf \frac1W\sum_{\substack{M\le i<N\\v_i<-\kappa/4}}\frac1i
      \ \ge\ \frac{\kappa}{6D}.
  \]
  Under each limit law, \(d-3b\ge-3D\) and its negative part has mean at
  least \(\kappa\). The probability it is at most \(-\kappa/2\) is
  therefore at least \(\kappa/(6D)\). Portmanteau for the larger open
  threshold \(-\kappa/4\) gives the stated lower bound, since the
  ordinary distribution of \(v_i\) has limit the distribution of
  \(d-3b\). The same argument applies to every violating subsequence.

* Escaped macroscopic price jumps force an absolutely continuous part
  of the ordinary price law on every interval they cross. If
  \(\theta\{b\le u<v\le b'\}=\epsilon>0\), then every Borel
  \(E\subset(u,v)\) satisfies
  \[
    \lambda_b(E)\ge\frac{\epsilon}{3D^2}|E|.
  \]
  A segment crossing the indicated interval places uniform mass at least
  \(|E|/D\) on \(E\), whereas the left-hand measure in (2) is dominated
  by \(3D\lambda_b\). If \(\lambda_b\) is singular with respect to
  Lebesgue measure, \(\theta\) must be concentrated on its diagonal:
  every strictly upward segment crosses a subinterval with rational
  endpoints. The nonzero escape in that case comes from slope
  concentration with endpoint prices coalescing.

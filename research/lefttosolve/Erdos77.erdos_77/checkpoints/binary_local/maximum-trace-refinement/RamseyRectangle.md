# A joint modulus for the actual two-parameter Ramsey numbers

Write \(F(a,b)=R(a+1,b+1)\). The original W16 rectangle comparison bounds any function satisfying the Ramsey Pascal recurrence on a finite rectangle by a binomial coefficient times a bound on its bottom and left edges. Applying it first to a single strip at an arbitrary point gives
\[
 F(a,b+d)\le {a+d\choose a}F(a,b).
\]
Then for \(a,b\le N,\ d=p+q\), both starting sides of the \(p\)-by-\(q\) rectangle are bounded by \({N+d\choose N} F(a,b)\). The interior costs at most \({p+q\choose p}\le 2^d\), proving
\[
 F(a+p,b+q)\le 2^d{N+d\choose N}F(a,b).
\]
This holds on the whole square of base points, including the axes. No comparison between \(a\) and \(b\) is required. A single term of the binomial expansion gives \(t^N{N+d\choose N}\le(t+1)^{N+d}\) for every integer tilt \(t\ge1\).

Consequently if \(a_i,b_i\le N_i\) and \((p_i+q_i)/(N_i+1)\to0\), then
\[
 \frac{\log F(a_i+p_i,b_i+q_i)-\log F(a_i,b_i)}{N_i+1}\ \longrightarrow\ 0 .
\]
Take logarithms of the tilted estimate, use \(\log(1+1/t)\le 1/t\), first fix large \(t\), and then let \(i\) grow. The lower inequality is Ramsey monotonicity. Since \(F(0,n)=1\), taking the anchor \((0,n_i)\) gives the canonical boundary limit
\[
 \bigl(R(d_i+1,n_i+1)\bigr)^{1/(n_i+1)}\ \longrightarrow\ 1
 \qquad\text{whenever}\qquad d_i/(n_i+1)\to0 .
\]
These are consequences of the classical Erdős–Szekeres binomial method. The new statements here formulate the joint displacement in terms of the actual registered graph Ramsey numbers and express its axis value using precisely the normalization in Erdős 77. The value along a positive diagonal direction remains undetermined. These two source modules require strict checking on the pinned graph toolchain.

The same estimate bounds a downward move by exchanging endpoints and handles incomparable points by applying it to their coordinatewise minimum. For \(d/(N+1)\le\delta\), the explicit upper bound for the normalized log difference is \(1/t+\delta\log(2(t+1))\). For \(0<\delta<1\) choosing \(t=\lceil1/\delta\rceil\) gives a uniform \(O(\delta\log(1/\delta))\) modulus. In particular any sequence of rescaled Ramsey surfaces has a subsequence converging on rational points of a bounded square, and the modulus extends it uniformly to a continuous function on that square. This compactness observation is a mathematical consequence. The current Lean sources target the finite rectangles, the quantitative logarithmic estimate and the two stated sequence limits.

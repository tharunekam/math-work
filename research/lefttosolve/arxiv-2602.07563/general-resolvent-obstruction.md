# The unmodified Newton norm does not extend to general rectangles

This records a failed intermediate inequality, not a counterexample to the matching-cost zero-free conjecture. All computations below are exact rational arithmetic, with an interior disk point.

Let `b = n-k`, `a_i = n*i/[k*(b+i)]`, and let `E f(i) = i*(f(i)-f(i-1))`. On functions vanishing at `0,...,d-1`, the diagonal-in-death-count part of the normalized queue recurrence is

\[
 (H_d f)(i)=(1-a_i u)(Ef)(i)+d a_i u f(i).
\]

For `n=k`, `a_i=1`, so the falling factorial basis `phi_l(i)=(i)_l` diagonalizes `H_d`: its eigenvalue is `l-(l-d)u`, whose modulus is at least `d` for `|u|<1`. This gives the useful saturated-case inverse estimate in the weighted Newton norm

\[
 N(f)=\sum_{l=0}^k |c_l|(k)_l,\qquad f=\sum_l c_l\phi_l.
\]

For general `n`, the proposed same estimate `N(H_d^{-1} f) <= N(f)/d` is false. Take

\[
 k=11,\quad n=12,\quad d=1,\quad u=1/2,\quad f=\phi_2.
\]

Solving the triangular system gives

\[
 \frac{d\,N(H_d^{-1}\phi_2)}{N(\phi_2)}
 =\frac{699167237}{637559136}>1,
 \qquad N(\phi_2)=110.
\]

The complete rational values and coefficients are in `norm-invariant-counterexample.json`; `check_norm_obstruction.py` reconstructs all eleven row equations and the full Newton expansion exactly. Command: `python check_norm_obstruction.py`; successful exit zero. There is no numerical root approximation and no boundary-limit issue.

One useful equivalent operator identity remains valid. Write `M f(i)=i*f(i)` and `beta=(n/k)*u`. Multiplying the equation by `b+M` gives

\[
 C_d=(b+M)E-\beta M(E-d),
 \qquad C_d\phi_l=l[b+l-\beta(l-d)]\phi_l+[l-\beta(l-d)]\phi_{l+1}.
\]

This bidiagonal representation might permit a different norm or a larger uniform resolvent bound. The exact counterexample excludes only the unmodified constant `1/d` argument. It does not affect the separately reviewed saturated bound, rectangular bound, or square cap.

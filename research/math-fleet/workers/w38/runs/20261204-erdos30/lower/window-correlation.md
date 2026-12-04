# Exact two-window correlation for a perfect difference set

Let a finite abelian group have order $v=k^2+k+1$. Suppose its subset $D$ has $k+1$ elements and every nonzero group element occurs exactly once as an ordered difference of elements of $D$. For real weights $f$ and $g$ on the group, write

    Z_f(t) = sum_i 1_D(t+i) f(i).

The centered bilinear identity is

    v sum_t Z_f(t) Z_g(t) - (sum_t Z_f(t))(sum_t Z_g(t))
      = k [v sum_i f(i) g(i) - (sum_i f(i))(sum_i g(i))].

For two windows W and U, this gives the covariance over uniform translations exactly.

    Cov(Z_W, Z_U) = (k/v) [ |W ∩ U| - |W| |U| / v ].

Translating U before taking the intersection gives any desired lag. The formula gives the full matrix of pair correlations for a collection of windows with different lengths. Setting W=U recovers the exact variance used in the long sparse arc argument.

Each offset i belongs to D at exactly k+1 translations. Two distinct offsets i,j are both marked exactly once because j-i has a unique ordered representation. Expand the weighted sums, group terms by offsets, and use those two counts. Subtract the product of the means. The equality v-(k+1)^2=-k gives the coefficient in the centered identity.

The Lean module constructs the translated columns from D and proves their intersection cardinality from unique differences. The eighth-moment estimate needed by the lower-bound analysis remains open.

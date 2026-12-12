# Actual remote annular second moment

Session: sess-20261211-2248-l8f5. Status: candidate complete on paper; native Lean and independent kernel verification PENDING. No registered H2/root or publication verdict is asserted.

The three owned modules use the original W9061606 EndpointTriangle.markPrefix, EndpointScale.count, CodeEnergy.count_lower and UniformCounts.fixed_jumps, and c022's finite Cauchy inequality. They do not modify those definitions or assume the desired bin density.

## Argument and exact constant

1. A finite physical annulus (lo*H,hi*H] is the disjoint union of bins (i*H,(i+1)*H], lo <= i < hi. Summing cardinalities and applying the existing finite Cauchy inequality bounds its population squared by (hi-lo) times its bin second moment. Adjacent index windows telescope exactly, including repeated boundaries and an empty range.
2. Under the original two-sided mean bounds, fixed_jumps gives a positive integer w and a threshold L with 2*count(j) < count(j+w). Let u=j+w and delta=count(u)-count(j). Then count(u) <= 2*delta. The original critical lower count at u-1 gives 4^(u-1) <=1042*m^2*u*count(u)^2. Multiplication by4 and the squared doubling inequality produce 4^u <=16672*m^2*u*delta^2.
3. At any enclosing top >=u, the annular portion of markPrefix(4^top) has cardinality exactly delta. When k<=j, its bins have width4^k and indices [4^(j-k),4^(u-k)). Cauchy and hi-lo<=hi give delta^2<=4^(u-k)*Z_window. Replacing u by top and cancelling the positive factor4^(u-k) yields 4^k<=16672*m^2*top*Z_window.
4. Choose R0=max L(J+1). For k<=r and R0<=r, sum n adjacent windows j=r+t*w in the same actual outer prefix with top=r+n*w. Exact telescoping yields n*4^k<=16672*m^2*top*Z, where Z is precisely the squared population sum over indices [4^(r-k),4^(top-k)). The case n=0 is retained. No m>0 assumption is required.

ExpectedTypes.lean will independently restate all twelve new public interfaces, then print their recursive axiom dependencies and those of the two original critical theorems. The planned hosted check uses Lean4.33.1 commit819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Formal Conjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Mathlib0df444a360eaa60ab8c11dca51a86af692955474, with genuine immutable original source dependencies.

Credits: preserve W96, W9061606,3727,6b31,4c82,e7c4,9c42,c022,7759,0366 and all previous authors. This finite remote second-moment estimate is separate from 0366's active low-annular proxy-mass scopes. Remaining numerical slack, the documented isolation exponent obstruction, the full H2 and the original problem remain open.

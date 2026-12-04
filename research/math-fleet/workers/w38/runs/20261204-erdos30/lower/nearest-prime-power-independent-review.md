# Independent review of the all-interval prime-power lower bound

The cyclic-window and closed-period arguments give the stated bounds for every integer N>=0 and q=p^e with p prime and e>=1. At N=0 the window inequality is zero on both sides. At N=q²-1 the window is the full group. At N=q² the augmented closed-period lift gives q+1 marks. The smallest field q=2 is covered in each case.

For q above sqrt(N), multiplying by q and using q>0 yields h(N)>=N/q. The improvement over 2sqrt(N)-q equals (q-sqrt(N))²/q. For q below sqrt(N), monotonicity transfers the q+1 construction. These are lower bounds on actual Sidon subsets.

## What follows from taking the best prime power

Let a<b be consecutive positive prime powers and write g=b-a. For

N_0=(a+1)b-1

one has a²<=N_0<b². The largest lower-side guarantee is a+1. For q>=b the ratio q/(q²-1) decreases, so the best upper-side window guarantee comes from b. At N_0 it equals

ceil[b N_0/(b²-1)]
 =ceil[a+1-(b-a-1)/(b²-1)]
 =a+1.

Thus the maximum of all the stated integer lower certificates is exactly a+1 at this integer N_0. This statement concerns the certificates; h(N_0) itself may be larger.

The deficit of this envelope is

sqrt(N_0)-(a+1)
 =[(a+1)(g-1)-1]/[sqrt(N_0)+(a+1)].

There is a power of two greater than a and at most 2a, whence b<=2a. For g>=2 the deficit is at least (g-2)/(1+sqrt(2)). Conversely the nearest-power estimate bounds the deficit by g on the entire interval a²<=N<=b². Since N_0 is comparable to a², the all-epsilon subpolynomial deficit for this envelope is equivalent to all-epsilon subpolynomial gaps between consecutive prime powers. Taking the maximum of the two neighbors cannot by itself remove such a gap. A better placement within one construction or a separate construction would need an additional argument.

## Lean source review

The finite-field data, cyclic lift and natural interval endpoints agree with the exact upstream predicate and extremal function. At pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 the signatures of Finset.sup_mono, Finset.card_filter, Finset.card_eq_sum_ite, Real.le_sqrt_of_sq_le and Real.sqrt_le_left agree with their uses. At Lean v4.33.1, Nat.le_of_mul_le_mul_left takes the product inequality followed by positivity of the left factor. The revised subtraction cancellation in CyclicWindowLower.lean adds back the same group element on each side. No further concrete elaboration problem was identified by source review. The hosted kernel receipt is the authoritative compilation result.

Ruzsa's survey, “Sidon sets from Erdős and Turán to yesterday,” Section 3, DOI 10.1112/jlms.70702, gives the classical q+1 claim by cutting a gap in Singer's construction.

# Independent review: one simple real zero for each nonsquare saturated board

Reviewed [the all-surplus proof](ALL_SURPLUS_UNIQUENESS.md) against the
independent-endpoint identity in [the earlier spacing argument](HIGH_ASPECT_UNIQUENESS.md).
Source SHA-256: `c203aed2dd53b1cf5966a24d173951cc6b24dc5d3ee4b1cf0e5a37b805c2745b`.
This review concerns the one open real pole interval, not any complex disk.

**Sign and loss.** All endpoint probabilities are positive on the open interval.
Only the all-zero endpoint configuration has the negative final factor; all
other final factors are positive. Dividing the remaining factors by those
of the all-zero configuration is legitimate even at surplus one, since
all those factors are positive in the *open* interval. In (3), differentiation
really produces the numerator (s(m-s)e_s): the identity behind it is
(H_s(x+s)+c_s=s(m-s)). It also yields the pointwise bound
(f_s ≤ H_s/c_s), precisely because (e_s ≤ H_s).

**Two covariance arguments.** With the support of nonzero endpoints fixed,
the coordinate laws are independent. The tilt T decreases and the loss
f increases in each endpoint. Tensorization of the independent-copy
covariance identity gives (E[Tf] ≤ E[T]E[f]). The last-spacing factor
is constant in this conditioning. Separately, the common mass at zero makes
the support uniform given its size n. A single uniformly random permutation,
with one independently sampled conditional positive label for each birth,
couples all these sizes by inclusion. Both T and the last-spacing factor
decrease along the coupled path. This checks the second use of covariance,
now on the single coordinate n. Jensen's (E[1/n] ≥ 1/E[n]) applies
since this law has already removed the empty support.

**Uniform ranges.** At (a=2) the right-side bracket at the left endpoint
is exactly one. At (a=1), (K ≥ 4), the lower bound (Kq ≥ 2/3)
is sufficient at (3/5). Both increase with the interval parameter.
For (a ≥ K), the crude harmonic bound in the paper gives
((x-x_1)D ≤ (K^2/2-K+1)/(K^2-1)<1/2) for every (K ≥ 2).
In the surplus-one tail (K ≥ 100), the bounds for (S/K,β/K)
follow already by inserting (1.43(1+1.6/99)(1+1/100)<1.48)
and (2(99/100)/[1.6(2+1.6/99)]>0.60). The terminal slope is
at least ((0.48K-1)/(K+1)>0.46) times K. This leaves a uniform
strict positive margin. The remaining exact finite comparison
reproduced the frozen receipt byte for byte: 22,295 broad comparisons,
127 detailed pairs for surpluses at least two, and all (2 ≤ K<100)
at surplus one.

**Direct polynomial check.** The [separate calculation](check_uniqueness_independent.py)
starts with the primitive normalized *original* triangle. It expands
((1+t)^dP((L+Rt)/(1+t))) from the Taylor coefficients at L,
where L and R are the interval endpoints. It does not use the probability
law, log slopes or rational bounds above. For each board in the
[receipt](UNIQUENESS_INDEPENDENT.json), the endpoint signs are opposite
and the coefficients have exactly one sign change. Descartes' rule
counts multiplicities, so each of these is an exact simple-root check.
The universal conclusion follows from the analytic proof, rather than
extrapolation from these checks. Neither constitutes an official Lean verdict.

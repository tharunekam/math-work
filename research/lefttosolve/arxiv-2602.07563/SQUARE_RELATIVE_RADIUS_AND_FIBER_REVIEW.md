# Review: positive square radius up to the pole, and a limitation of fiberwise proofs

2026-12-04. Root read the complete proof SQUARE_POSITIVE_FULL_RADIUS_RELATIVE_TUBE.md (5d31bb4a13edbf5d419d846a46b34fd0ed1ab96b). Its prerequisite SQUARE_POSITIVE_MACROSCOPIC_VARIANCE_TUBE.md has also passed an independent second review.

## A physical relative-width theorem at all finite ranks

Under the positive reciprocal age tilt, B+theta L is the positive homogeneous total potential of 2k-2 positive variables. Scaling in the entire orthant establishes its exact Gamma law, and not just a variance estimate. The difficulty is to bound the fluctuation of B alone.

Root checked both score integrations for each conditional age density. They use the finite boundary density p(0) and the actual pure exponential upper tail. The antitone slope s and the increasing s-relative weight min(s,c)/s imply the covariance bound (3) also when the slope vanishes on a tail. Its zero-denominator cases are harmless. Since the active stages are precisely an initial segment, theta times each age-penalty gap derivative equals min(s,theta d_i). Thus the gap derivative of the conditional mean of B is between zero and i+V_i.

The stronger log-coordinate Hessian bound retains the diagonal E_i V_i from differentiating V(exp y). Its remaining Hessian term is positive semidefinite. Mollification and finite-energy approximation give the stated diagonal variance inequality. The integration by parts identity E[E_i(i+V_i)]=1 is valid separately at each gap since the density has zero boundary flux after multiplication by E_i and an exponential upper tail. This bounds the variance of the conditional mean by k-1.

For fixed gaps, the age density increases at logarithmic slope at least 1 below G_(b*,j) and decreases at slope at least 1/2 beyond G_(a*+1,j). Translation gives the claimed one-sided exponential tails without requiring a normalized mode height. Root checked the empty-interval conventions. The intermediate window uses only gap indices between k/(2theta+1) and 2k/(theta+2); their ratio is below four. The dominated second moment is therefore at most 2(1+log 4)^2, including the ceiling/floor boundaries. The variance per conditional age is below 44, uniformly even when theta tends to infinity.

Combining conditional independence with the marginal variance bound gives Var(B)<=45k. Centered L2 triangle against the radial Gamma variable gives Var(theta L)<=68k. The x>=3/7 and x<=3/7 estimates overlap with strict slack under the bound 380k/(1-x)^2. The centered characteristic-function real part remains strictly positive at the displayed inclusive width since 380/(2*14^2)<1. Verdict: PASS as ordinary finite-board mathematics. This is a physical neighborhood of the full positive square radius, not the full complex disk.

## Actual conditional matching fibers can vanish

Root separately reviewed SQUARE_OPTIMAL_CONE_FIBER_OBSTRUCTION.md (17326857bea85bf37037e30e7aef9ef4d31a6c79). Fixing one cheap Hamiltonian directed cycle and all remaining off-cycle costs above its total B is a nonempty open positive-probability event. Apart from that entire cycle, no nonidentity permutation can use only its arcs and diagonal entries: every nontrivial cycle made only of those arcs must be the full Hamiltonian cycle. The selected diagonal fiber is therefore exactly the simplex with total at most B.

The scale 1-z=(k+w sqrt k)/B transforms its unnormalized Laplace integral to a half-Gaussian limit uniformly on compact w-sets. The explicit logarithm inequality gives Gaussian domination at all k>=2. The entire limit has order at most two, cannot be an exponential of a polynomial by its inverse-linear decay on the negative ray, and therefore has a zero; the differential identity makes all its zeros simple. Rouché gives actual finite zeros approaching the rescaled limit. Choosing B in the stated open interval puts these zeros O_A(1/sqrt k) from each fixed negative point. This is a zero of a conditional fiber, including positive-probability families of them, not of the physical transform after averaging over those fibers.

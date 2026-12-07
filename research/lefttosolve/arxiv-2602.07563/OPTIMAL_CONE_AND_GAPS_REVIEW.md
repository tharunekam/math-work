# Root review: the optimal matching cone, independent gaps and the critical singleton

2026-12-04. These results are ordinary mathematics. None implies unrestricted physical-disk nonvanishing.

## A variance inequality for every physical board

Source: ALL_RECTANGLE_OPTIMAL_CONE_VARIANCE_TUBE.md, blob 219836cbf6014ebe9a15618b146b7aa4486f996e. Root and the independent dense proof agent read the complete derivation. PASS.

Row and column permutations act transitively on the size-k matchings. Different matchings tie only on finitely many null hyperplanes. The scalar tilt is invariant under the same action, so the selected matching's conditional cost law equals the physical tilted cost law. Replacing that law by independent selected weights without the optimality constraints would be incorrect; the argument retains those constraints in g.

For every fixed selected vector (even off the positive orthant), taking all other entries large enough gives positive mass. The rival inequalities are affine, and increasing a selected coordinate tightens only the constraints of rivals omitting it. The marginal g is consequently positive, coordinatewise decreasing, and log-concave by Prékopa. Box localization of the selected coordinates justifies the usual integrable version of the marginal theorem.

In logarithmic selected coordinates the Jacobian adds a linear term to the potential. Convexity and coordinate monotonicity of -log g imply convexity after componentwise exponentiation. The Hessian is bounded below by diag(s exp(y_i)), s=1-x. The Brascamp–Lieb inverse-Hessian bound gives Var(sum a_i)<=E(sum a_i)/s. For its precise form see Bobkov and Ledoux (2000), eq. (1.5), and Brascamp and Lieb (1976), cited in the manuscript. Each conditional selected density is Exp(s) reweighted by an antitone function, so its expectation is at most 1/s. Root also checked mollification of the original finite convex monotone potential, optional uniform-convex regularization, and domination for the first two moments.

Centering the tilted characteristic function preserves its modulus and makes its real part at least 1-h^2 Var(C)/2. Hence Var_x(C)<=k/(1-x)^2 and the open zero-free cone is valid for every physical integer board and x<1. The change to saturated u=z/n gives half-width sqrt(2/k)(A+1/n) at Re u=-A. It does not give constant width at the square as k grows.

## Independent positive gaps for the physical 2k by 2k transform

Source: DENSE_INDEPENDENT_GAPS_AND_CUTOFF_TAILS.md, blob 46873388aea7a21694718bd622cbcf3200b6e795. Root read the complete argument. PASS.

The normalization is explicit: F_k(u)=E exp(4k u C), v=2u. Ordering the U coordinates and integrating each V adds the overshoot term. The resulting bracket solves the stated inhomogeneous linear ODE with initial value one. The v-dependent exterior cancels exactly, leaving the independent gap rates R_s=k+s(1-X_s). Integrating the true outer cutoff against k exp(-kT) gives these rates; division at v=0 gives the normalized physical expectation with no missing constant.

The variation-of-constants expression in each factor J is the Laplace transform of a positive age law of mass one when the gaps are real. On a common complex ray with Re c=1 its atom has unchanged real attenuation, and the continuous part costs one factor |c|. With the ordered-coordinate Jacobian this gives the stated sec(arg T)^(2k) bound using the real reference Re(vc). The tail's exponential Chernoff tilt includes one additional Exp(k) variable; its tilted last-density supremum cancels that factor's normalizer. These are exact bounds. They have not been shown to cover the gap between the central complex saddle and both physical tails.

## Critical unfielded singleton

Source: SQUARE_UNFIELDED_SINGLETON_CRITICAL_ZEROS.md, blob 72306dffe38ede0741739707c104a6d8d5e7da9c. Root checked its full gamma-ratio and Rouché argument. PASS.

Under u=-1+w/log(k), the bounded quadratic root differs from u by O(1/k) uniformly on compact w-sets. The lower-index gamma bound has a relative O(1/j) remainder, and the complementary large-index product contributes 1+O(j/k) through j<=k/2. Thus the individual lower-index errors after multiplication by k are bounded by O((1/log k+j/k+1/j)/j). They sum to O(1); the upper half and empty endpoint also cost O(1). The derivative bound O(1/x^2) justifies replacing the remaining weighted harmonic sum by its integral uniformly on compact w-sets. The standard gamma ratio expansion is recorded in NIST DLMF §5.11(iii).

After division by log k the limit is 2 integral_0^1 exp(ws) ds. Its simple zero at 2 pi i attracts an actual singleton zero by Rouché. Even without artificial fields this obstructs a rank-uniform neighborhood of the whole closed negative diameter for the entire deletion family. The result neither locates these singleton zeros inside the unit disk nor produces an all-label physical zero.

# Asymmetric beta-weighted binomial chord-gap correction (2026-12-13)

Scope: W67 independent repeated-fibre lower construction. Fixed construction, not an exact extremal density. Let (u\in[0,1]), (v=1-u), and (f_i(u)=1-A_i(b_i+d_i v)^{e_i}) with nonnegative parameters and survival factors. The exact endpoint chord has gap
```
f_i-h_i = A_i sum_{m=2}^{e_i} binom(e_i,m)b_i^(e_i-m)d_i^m u sum_{a=1}^{m-1} v^a.
```
This follows from v-v^m=(1-v)(v+...+v^(m-1)). It also lower bounds the gap for any nonnegative directed lower chord h_i. For cap J, set C_{i,a}=A_i sum_{m=a+1}^{min(e_i,J)} binom(e_i,m)b_i^(e_i-m)d_i^m (empty sum zero). Then f_i>=h_i+sum_{a=1}^{J-1}C_{i,a}u v^a. All terms nonnegative.

For arbitrary integer multiplicities L_i, expand the product of these lower factors in formal variables z_a replacing u v^a. Every coefficient is a nonnegative combination of products of the affine h_i. If h_i have nonnegative slopes, these coefficient polynomials have nonnegative ordinary u-coefficients and are convex. For a multi-index s, S=sum s_a and T=sum a s_a, the corresponding term has weight u^S v^T. Its normalized beta mean is (S+1)/(S+T+2) and its integral mass is S!T!/(S+T+1)!. Therefore Jensen bounds the integral below by this mass times the coefficient polynomial at that mean, for every retained multi-index; summing arbitrary retained terms is valid. Alternatively each nonnegative ordinary monomial integrates exactly by the same beta factorial formula, giving a cancellation-free exact polynomial representation when all terms are retained and chords are exact. These identities have no rank or multiplicity restriction.

In this replay retain the previous symmetric C_{i,1} first- and second-order terms unchanged (including the symmetric two-node Beta(2,2) rule), plus the separate first-order terms for a=2,3,4 with cap J=5. Write B_a(u)=sum_i L_i C_{i,a} h_i(u)^(L_i-1) product_{j != i} h_j(u)^L_j, omitting zero L_i. The added lower bound is B_2(2/5)/12+B_3(1/3)/20+B_4(2/7)/30. This does not double-count any previously retained monomial in the formal variables. Nonnegative truncated convolution evaluates each B_a without division by h_i. At each subcell the directed curvature summands are computed as in the preceding binomial replay and reused for each applicable a. All new multiplications/divisions are rounded down; the previous early exit discards the entire incomplete correction. The previous repair numerator is inherited, not re-enumerated.

## Replay

Fetch the five exact input blobs in the receipt from source commit ffdd96c4d64da6888ba3271b9b1b1a39d5233ea2. Parse the final JSON fenced blocks of the first two inputs and JSON of the third/fourth. Invoke asymmetricReplay(source,prior,prev,local,baseline), with source the fifth input. Invoke regression() for the finite rational gap checks. Exact floors, previous five-node counts and original selected savings are asserted in the patched source, and the incremental saving is measured against the pinned binomial receipt. Two executions reproduced both outputs.

* d(20,14) >= 999165554031112838484265664219/10^30 at q=277, gain 1020724006042437/10^30.
* d(19,14) >= 997680192473585105235325564795/10^30 at q=246, gain 1316923442299194/10^30.

The density result remains conditional on the established repeated-fibre construction and directed arithmetic argument; the new Lean request covers geometric gap identities and rational comparisons only. Root IN_PROGRESS.

# A simultaneous Fourier circulation certificate for all component phases

Written mathematics and independent finite replay; not a kernel theorem. Assume the fixed matching-support family, initial fair optimum, small positive price and constrained network of priced_nonneutral_component_debt.md. Let q be the number of interaction components. For each component j let d^j be the signed capacity perturbation supported on its own conflict arcs, with entries mu*h_l/2. All 2^q networks with capacities c+sum_j sigma_j d^j for sigma in {-1,1}^q have maximum flow value B0, by the same legal-lattice and literal repair argument. Choose any maximum flow f_sigma in each. This does not assume unique or jointly chosen extremizers.

## One fair flow and all component circulations

Set f=E_sigma f_sigma and g_j=E_sigma sigma_j f_sigma. Then f is a fair maximum flow and every g_j has zero divergence at all vertices, including terminals, because the flow value B0 is constant. Project all these arc vectors to the membership-signature quotient used in the preceding theorem. For each interclass arc e, choose the forward residual if the arc crosses any family cut forwards, otherwise the backward residual. Let r_e be its capacity in the residual of f. Let H_e=c_e+sum_j |d^j_e|, and define the nonnegative random variable h_e(sigma) as the forward slack c_e+sum_j sigma_j d^j_e-f_sigma(e) in the first case and the backward flow f_sigma(e) in the second. Thus 0<=h_e<=H_e and E h_e=r_e. Backward-only arcs carry no capacity perturbation. The vector z_e=(d^j_e-g_j(e))_j is precisely the vector of first-order Fourier coefficients E sigma_j h_e, with an overall minus sign in the backward-only case.

Consequently, simultaneously on every interclass arc,

    ||z_e||_infty <= r_e,
    ||z_e||_2^2 <= Var(h_e) <= r_e(H_e-r_e).

The first uses nonnegativity. The second follows by orthogonality of the independent signs (subtract the constant coefficient and apply Bessel's inequality), then h_e^2<=H_e h_e. The assertion includes q=0 and zero residual arcs. Unlike the two-flow proof, this gives a single fair flow f and one coherent list of q circulations, independent of any subsequent coefficient vector. It does not claim that f+sum a_j g_j is feasible at arbitrary phase a.

Writing R=sum_e r_e and C=sum_e H_e over interclass arcs, R<=M<=sum_{T in family}(B(T)-B0), where M is the union residual debt of this one fair flow. The quotient divergence vector b(v)=(div d^j(v))_j equals the divergence of z. Triangle inequalities for the two norms give

    sum_v ||b(v)||_infty <= 2 R,
    sum_v ||b(v)||_2 <= 2 sum_e sqrt(r_e(H_e-r_e))
                     <= 2 sqrt(R(C-R)).

The last step is Cauchy-Schwarz. These statements are independent of q; the second bound trades debt against total interclass capacity. It can be weaker than a componentwise estimate if the network has large implication capacities. Loops in the quotient contribute no divergence and are omitted. All norms and flows are on the same quotient and same arc list, retaining parallel arcs.

## A logarithmic Euclidean refinement

For r_e>0 and H_e>0 put a probability law on the phase cube with density h_e/r_e relative to uniform. Its relative entropy is at most log(H_e/r_e). For any vector t the entropy variational inequality gives

    t dot E_tilt sigma <= D(tilt||uniform)+log E_uniform exp(t dot sigma)
                       <= log(H_e/r_e)+||t||_2^2/2.

For completeness the first inequality follows from nonnegativity of relative entropy with respect to the exponential tilt, and the second from independence and log cosh x <= x^2/2 (integrate tanh x <= x for x>=0, using evenness). Taking t=E_tilt sigma gives ||z_e||_2 <= r_e sqrt(2 log(H_e/r_e)). Zero mean implies h_e=0 and z_e=0. Thus for R>0,

    sum_v ||b(v)||_2 <= 2 R sqrt(2 log(C/R)).

Indeed by weighted Cauchy-Schwarz and concavity of log, sum r_e sqrt(log(H_e/r_e)) <= R sqrt(log(sum_{r_e>0} H_e/R)) <= R sqrt(log(C/R)). The bound is zero at R=0 by the exact arc statement. This refines the square-root debt bound when R/C is small. It is a written entropy argument, not a numerical finite certificate.

In particular all components have exact simultaneous circulations when the family is neutral. The new result supplies a shared certificate and simultaneous norms for nonneutral families, rather than a different flow for each phase vector. It remains conditional on a fixed matching-support family; no bound on R for changing rows or unrestricted vacancy price is proved.

## Exact replay

The companion JS reuses the independently constructed actual-cube fair networks, implication closure and augmenting-path flow enumeration from priced_nonneutral_component_debt.js. It exhausts Q2/Q3 graphs and samples 96 deterministic greedy Q4 graphs. It enumerates all sign patterns of each retained matching-support family, tests actual mincut values against the flow values, then uses integer-scaled averages and Fourier coefficients to check both arc bounds, all component circulations, the quotient infinity-norm inequality and every residual cut identity. The Euclidean divergence and entropy bounds follow from the written inequalities above, and are not asserted as independently replayed numerical inequalities. Output:
{
  "schema": 1,
  "graphs": {
    "2": 15,
    "3": 2902,
    "4": 96
  },
  "rows": 9120,
  "stationary": 2674,
  "families": 10696,
  "matching_families": 9882,
  "closure_checks": 507072,
  "phase_cubes": 9882,
  "phase_failures": 0,
  "flow_checks": 16805,
  "cut_identities": 42267,
  "vector_arcs": 194420,
  "quotient_bounds": 9882,
  "nonzero_signed_supports": 1039,
  "positive_vector_debt": 1039,
  "neutral_bounds": 3161,
  "max_components": 4
}

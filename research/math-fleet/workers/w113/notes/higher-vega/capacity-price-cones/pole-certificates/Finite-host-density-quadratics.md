# Every finite rational host has a piecewise-quadratic density spectrum

Fix a finite simple host F with m≥1 sites, positive rational fibre masses w_i=n_i/D of total one, rational selection quota q=Q/D, and common biregular block density p∈[0,1]. Write B_F(p) for the smallest unordered physical q-selection energy over all such graphons, and b for the complete template's minimum. The rectangular reduction and the nonempty high-density equality interval are proved in `Fixed-host-biregular-threshold.md` at 40adb9af06c0933f3129a731966eef92c0af7def.

**Theorem.** The entire spectrum B_F(p) is a lower envelope of finitely many quadratic polynomials with rational coefficients, each restricted to a closed interval with rational endpoints (singletons allowed). Every endpoint of a maximal polynomial piece, including the smallest density above which every realization has minimum exactly p b, is rational or quadratic algebraic. Moreover, let

    K = (2m)! D^{4m},           γ = 1/(30 D² K²).

Then every common-density biregular realization at 1−γ≤p≤1 has β_q=p b. This last bound is explicit and uniform over all graphs and all site masses and quotas with the stated m,D. The fixed-host proof often gives a much larger interval, and the exact odd-cycle spectrum gives sharp thresholds for balanced cycles.

## A finite polyhedral arrangement

In relative site coordinates s_i=x_i/w_i∈[0,1], the quota is Σn_i s_i=Q. Scale energy by D². The allowed edge ij contributes n_i n_j L_p(s_i,s_j), where

    L_p(x,y) = max{0,x(y−1+p),y(x−1+p),p(x+y−1)}.

If x≤y, x(y−1+p)≥y(x−1+p), and

    x(y−1+p)−p(x+y−1) = (1−y)(p−x).

Thus when x≤p the active term is x(y−1+p) or zero, according as y≥1−p or y≤1−p. When x≥p the active term is p(x+y−1) or zero, according as x+y≥1 or x+y≤1. This covers all p, including when p and 1−p reverse order. The switch hyperplanes are site bounds 0,1, equalities s_i=s_j, s_i=p, s_i=1−p and s_i+s_j=1. Include the quota equality throughout. The normals in s are constant integers; right sides are affine in p.

Fix a relatively open face at a parameter value p, and choose a maximal independent list of its s-coordinate equality normals E. On the closure of this face the objective is a quadratic in s whose Hessian H is a constant integer matrix. Its linear coefficient vector is u+pv and its constant term is affine in p. The face constraints read Es=a+p c, together with finitely many remaining weak sign constraints; additional equalities with dependent normals are also retained in testing feasibility. For a stationary point the square Lagrange system is

    Hs+Eᵀλ = −u−p v,          Es = a+p c.

Its coefficient matrix is constant in p. If nonsingular, it yields one rational-affine candidate s for each p. The admissible p form an interval with rational endpoints after substituting in all the linear face constraints and intersecting [0,1]. Substitution in the edge objective gives a polynomial of degree at most two. Using closures only adds genuinely feasible points, where the formulas on adjoining pieces give the same original energy.

For completeness, at each fixed p choose a minimizing point on a face of smallest s-dimension. A stationary system there cannot be singular: a nonzero homogeneous solution has a nonzero s component since E has independent rows. A consistent singular stationary line preserves the face equalities and the value of the quadratic. Follow it until reaching a boundary face, contradicting minimality of dimension. The same argument handles zero-dimensional faces by the full-rank equality matrix. Therefore one of the listed candidates always attains the true minimum. Every listed candidate is feasible on its recorded interval, so the lower envelope is the true B_F. Interval boundaries are rational, and switches between distinct quadratics have degree at most two. Identically coincident pieces can be coalesced.

## An explicit interval near density one

The scaled complete minimum D²b is an integer. Indeed a minimizing endpoint fills all but at most one site either fully or not at all; the remaining selected amount is also an integer in units 1/D because the quota is Q/D. The Lagrange system has order at most 2m. Its integer entries and each separate coefficient of its affine right-hand side have magnitude at most D². For the gradient this follows since the total edge coefficient sum Σ n_i n_j≤D²/2; for the quota and other constraints it follows directly from their displayed integer normals and right sides. Leibniz' determinant formula therefore bounds every determinant that occurs in Cramer's rule, including the two column replacements for each variable, by K. Write a candidate as s_i=(A_i+B_i p)/c with 1≤c≤K and |A_i|,|B_i|≤K.

After multiplication by c, all linear feasibility tests have integer coefficients at most 3DK in absolute value. Each switch normal has ℓ¹ norm at most two, and the quota normal has norm D. After multiplication by c² each candidate energy comparison to the scaled complete upper pD²b is an integer quadratic of coefficient height at most H₀=10D²K². For each edge the central product s_i s_j+(p−1)s_i contributes at most 4K² before its weight n_i n_j; the other possible edge terms are bounded by 3K². The complete reference contributes at most D²K², and the stated H₀ allows room for all signs.

A nonzero integer polynomial of degree at most two and height H₀ has no root in (1−1/(3H₀),1). If its value at 1 is nonzero, that value has magnitude at least one, and its derivative has magnitude at most 3H₀ on [0,1]. If 1 is itself a root, any second distinct root differs from 1 by a nonzero rational with denominator at most H₀, by dividing by p−1. Identically zero comparisons have no sign switch. The same exclusion applies to all feasibility endpoints.

The earlier local rigidity theorem supplies equality throughout some interval below one. Within (1−γ,1) neither feasibility nor the sign of any candidate's comparison to pD²b can change. Equality therefore holds throughout this explicit interval, including its boundaries by continuity of the compact minimum. If a threshold itself is positive, its location is an endpoint of feasibility or a zero of a comparison with the linear complete reference. The argument bounds its algebraic degree without needing an unrestricted quantifier-elimination bound.

`verify-density-quadratic-controls.py` checks the active-term rule in exact fractions and constructs several full rational stationary branches, verifying their values directly at intermediate densities. It separately tests the elementary root-exclusion arithmetic on bounded-height polynomials. These are finite regression controls for the symbolic argument.

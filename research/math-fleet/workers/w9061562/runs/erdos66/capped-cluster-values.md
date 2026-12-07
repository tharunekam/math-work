# All cluster values in the capped construction

The set in global-upper-bound.md can be chosen so that the set of subsequential limits of r_A(n)/log n is exactly [0,c], for the same prescribed c>0 and the same high windows. This is an ordinary mathematical strengthening of that construction. It leaves the requirement of a single positive limit open.

In the finite quotient model of subpower-integer-windows.md retain a two-sided additive concentration event at every quotient target 0≤q≤2R. The variance is bounded by a constant times λ uniformly, since the mean is at most (π+o(1))λ as in global-upper-bound.md. The independent off-diagonal unordered indicators and bounded diagonal therefore give |r_B(q)−E r_B(q)|≤ηλ+O(1) with positive simultaneous probability, where η→0 and η²λ/log R→∞.

Define f(0)=1 and f(x)=min(1,1/sqrt(x)) on x>0. At each integer i the marginal selection probability is f(i/λ). For q≤R neither summand is truncated by the upper endpoint. The product f(u)f(t−u) has total variation at most 2 on [0,t], by the product inequality for bounded functions of variation at most one. The grid sum including both endpoints differs from λ times the integral by O(1), uniformly in t=q/λ. The correction for the diagonal is also O(1). Thus

    E r_B(q) = λ Φ(q/λ) + O(1),
    Φ(t)=∫₀ᵗ f(u)f(t−u) du.

The function Φ is continuous. It equals t on [0,1]. After substituting u=tv, its integrand on [0,1] becomes min(sqrt(t),1/sqrt(v))min(sqrt(t),1/sqrt(1−v)), which increases to the integrable arcsine density. Hence Φ(t) increases to π.

For any fixed t>0 choose n_j=M_j floor(t λ_j). The two quotient indices q and q−1 lie in [0,R_j] eventually, and their normalized counts both tend to Φ(t). The ordinary carry identity and the uniform cyclic count μ_j(1+o(1)) give r_S(n_j)=(Φ(t)+o(1))λ_j μ_j for the finite stage. These targets exceed twice the old frozen endpoint and are within the new horizon; replacing the prefix changes the count by at most 8K_j L_j=o(log n_j). Since log n_j∼log M_j and λ_j μ_j=(c/π)log M_j, the limiting value is cΦ(t)/π. The same selected sequence of stages works for every fixed t, because the concentration event was uniform over all quotient targets. Continuity realizes every intermediate value. The low and high intervals give the endpoints, and the global cap excludes values above c.

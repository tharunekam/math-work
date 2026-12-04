# Pattern-aware ten-witness certificate near a literal 5-cycle

This is an exact derivation and integer replay, not a Lean receipt. The full Vega target remains open.

Fix an ordered induced cycle of five literal vertices. Class j consists of vertices adjacent to both cyclic neighbors of literal j, including literal j. The five classes are disjoint, and the union of classes i and i+2 is independent. Let y_j be class masses; e the total mass outside the classes; tau the total nonliteral mass inside the classes; tau_j the nonliteral mass of class j. Define t_i=2/5-y_i-y_(i+2). Under the target independent-set bound, t_i>=0, sum t_i=2e, and y_i=1/5-e+t_(i+1)+t_(i+2). These are exact identities; all indices are modulo five.

For each i and b in {false,true}, take full classes i and i+2. The literal pivot p is i+3 for false, i+4 for true; its adjacent full endpoint h is i+2 for false, i for true. A bad vertex is selected precisely when it has no literal neighbor among the two full literal vertices. Write z for total selected bad mass and z_p for the portion adjacent to the literal pivot. The half fills both classes, takes all selected bads, then places residual r=1/2-(y_i+y_(i+2))-z=1/10+t_i-z at p. If e<=1/10 and e+max_j tau_j<=1/10, each witness is feasible: r>=1/10-e>=0, and y_p>=1/5-e+t_i, so the literal mass y_p-tau_p>=1/10+t_i>=r. Good classes have no internal or mutual full/full edges. Between full classes and the literal pivot only class h contributes, with weighted ordered energy at most 2r*y_h.

Its ordered energy is therefore bounded by
`2(1/10+t_i)y_h -2z*y_h +2*E(full twins,selected bads)+2(1/10+t_i)z_p+z^2`.
Here E counts one orientation. There are no selected-bad/full-literal edges; bad/bad ordered energy is at most z^2; using r<=1/10+t_i in the pivot bad term is valid.

The mean baseline over the ten witnesses equals 1/5 sum_i (1/2-Y_i)Y_i, Y_i=y_i+y_(i+2), hence 1/25+3e/25-(sum t_i^2)/5. Since sum t_i=2e, 5 sum t_i^2 >=4e^2 (sum squared deviations is nonnegative). The baseline is at most 1/25+3e/25-4e^2/25.

For individual bad mass of a vertex with unique literal neighbor q, exactly six masks select it, and in two of these the pivot is q. Rotate q=0. Its selected endpoint multiplicities are (0,2,1,1,2); the two pivot-hit pair indices are 1,2. Thus its per-unit contribution from -2z*y_h+2(1/10+t_i)z_p averages to
`-1/5+6e/5-(3t0+t1+t2+3t3+2t4)/5 <= -1/5+4e/5`.
For a bad vertex with no literal neighbor, all ten masks select it, none place an adjacent literal at the pivot, and the same per-unit mean equals -2/5+2e/5 (each endpoint class occurs twice).

Use z^2<=e*z. In the single-neighbor case this adds 3e/5 per unit; in the empty case it adds e. The crude full-twin cost 2*tau*z adds 6tau/5 or 2tau per unit. The resulting singleton bound -1/5+7e/5+6tau/5 dominates the empty bound -2/5+7e/5+2tau whenever tau<=1/4. Multiplying by total bad mass e and adding the baseline gives
`mean Q <= 1/25 + e*(31e+30tau-2)/25`.
Consequently **31e+30tau<=2 suffices**: it implies e+tau<=1/15, hence the required pivot feasibility and tau<=1/4.

A stronger graph-specific pool improves the twin coefficient. If v has one literal neighbor q, no neighbor of v can lie in class q+1 or q-1 (those classes are adjacent to literal q). Class q is never full when v is selected. Each remaining class q+2 or q-2 is full on only two of the ten choices with v selected. Therefore each ordered-factor-two bad/twin product has mean multiplier at most 2/5. If v has no literal neighbor, every particular class is full on four of ten choices, giving multiplier 4/5. Sum the actual edges or bound all candidate twin mass by tau. The singleton bound becomes -1/5+7e/5+2tau/5, dominating -2/5+7e/5+4tau/5 for tau<=1/2. Thus
`mean Q <= 1/25+e*(31e+10tau-2)/25`.
**31e+10tau<=2 and e+max_j tau_j<=1/10** suffice. The second condition is retained explicitly; the first alone can permit too little literal pivot mass. Both claims give a feasible sparse fractional/one-pivot half; they do not resolve weights outside these regions.

The accompanying BigInt replay checks all six literal-neighbor pattern rows and the pooled bad/full-twin multiplicities over all 158 induced Vega C5s. No floating-point coefficient computation is needed.

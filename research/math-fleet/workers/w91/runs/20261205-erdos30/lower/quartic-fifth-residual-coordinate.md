# The remaining coordinate of the second moment

Use the notation of quartic-fifth-second-moment.md. Set v=x/y, z=x², N=(xy)⁻¹, Q=q+1, L=2(q−1). For a=0,1,2 write the moment M_(a,2−a)=B_a+C_a T_q, where B_a is the bounded rational expression obtained there. The coefficient of T_q has a bounded formula with no zeros for any primitive generator in a quadratic field of order q² with q≥5.

Put D=∏_{j=1}³(v⁴−vʲ) and

$$
 S(t)=\sum_{h=1}^4\frac{t^h}{\prod_{1\le j\le4,\ j\ne h}(v^h-v^j)}
     =\frac{t(t-1)(t-v)(t-v²)}{D}.
$$

The four nodes v,v²,v³,v⁴ are distinct. The polynomial on the left vanishes at zero and at 1,v,v². For the last three arguments it is a third divided difference of a polynomial of degree at most two. Its coefficient at t⁴ is 1/D. This proves the identity over every characteristic. Substituting it into the partial-fraction expression gives

$$
 C_a=-(-1)^a v^5 N\, S(zv^{a-1}).
$$

Each root 1,v,v² has norm one. The norm of z v^(a−1) is Norm(x)², which differs from one since Norm(x) has order q−1>2. The other root zero is also impossible. Hence every C_a is nonzero.

Conjugation sends v to v⁻¹, z to z/v² and D to −v⁻¹⁸ D. For j=0,±1 this gives S(zvʲ) conjugate to −v¹⁰ S(zv^(−j)). It follows that C̄₁=−C₁ and C̄₂=−C₀, including in characteristic two. Also

$$
 \frac{C_2}{C_1}=-\frac{S(zv)}{S(z)}
     =-v³\frac{zv-1}{z-v²}
     =-\frac{x^{-1}y^{-1}-y^L}{x^{-2}-x^L}.
$$

The last expression is exactly the homogeneous ratio ΔM_(2,0)/ΔM_(1,1) required by the degree-one telescoping relation when the two first moments agree.

To see the consequence, take any base-field linear combination of genuine or candidate block weights matching the zeroth and first moments of P, and write M* for its moments. The mixed difference M*_(1,1)−M_(1,1) is in the base field. Thus

$$
 D_0=\frac{M^*_{1,1}-M_{1,1}}{C_1}
$$

has trace zero. Replacing T_q by T_q+D_0 in the rational moment formulas reproduces the mixed candidate moment by definition. The ratio above gives its pure (2,0) moment as well. Conjugation, C̄₂=−C₀ and D̄₀=−D₀ give (0,2). The required replacement still has the mandatory trace N and is unique since C₁≠0. If both candidate blocks have independent zeroth and first coordinates over the extension, their uniquely determined amplitudes lie in the base field: all zeroth coordinates lie there, and all first coordinates lie on the same one-dimensional base-field line by the degree-zero trace relation. Divide that coordinate by a nonzero element of the line.

Consequently the known trace of T_q cannot exclude a matching first-moment model. The degree-two certificate detects whether the actual remaining trace-zero coordinate equals this unique candidate. This result describes the limitation of the moment calculation. No finite-field generator distribution or all-q fifth-site conclusion follows from these identities alone.

The interpolation identity, both conjugation identities and the two displayed coefficient ratios were independently expanded as rational functions in SymPy. All five differences reduced exactly to zero. Their algebraic derivation above works in every characteristic because only explicitly nonzero factors are inverted.

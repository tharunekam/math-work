# Physical-scale mixture complexity at a positive derivative

Let Z=Σ B_p w(p), w(p)=log(p/(p−1)), for independent bits of mean 1/p. Assume the ordinary CDF of Z has a finite positive derivative d at y, equivalently d=xF′(x) at x=exp(−y). Let Y=1/h tend to infinity, H=log Y, I a fixed bounded interval of positive length, and Q the joint prefix through Y conditioned on Z∈y+hI. Fix an integer k≥2 and separated exponent bands 30/43<a₁<b₁<⋯<a_k<b_k<1. The ith block A_i contains primes Y^{a_i}<p≤Y^{b_i}. The complementary prefix is A₀.

Write S for exactly one mark in each named band, λ_i=log(b_i/a_i), θ=∏λ_i exp(−λ_i), and
\[
 Γ=Σ_i(1+a_i−2b_i)−(1−a₁).
\]
The conditional Poisson theorem (W28 e342fdcc071b376ce7fb7de46fe0d52f93bb8415) gives Q(S)→θ>0. For every mixture P of K probability products across A₀,…,A_k, its overlap with the subprobability Q restricted to S satisfies
\[
 \mathrm{overlap}\le O(1/H)+C(KY^{-Γ})^{1/k}.
\]
Overlap is the total of the pointwise minima. The constant depends on the fixed bands, I, center and k, independently of K,Y and the comparison laws. Thus K=o(Y^Γ) gives total-variation error at least θ−o(1) for the full law. For the normalized conditional law on S, overlap tends to zero and TV tends to 1 against the same products: rescaling its true masses multiplies the upper bound by at most 1/Q(S).

For every finite exponent κ, choose a fixed k and then fix narrow separated bands close to any t∈(30/43,1) so that Γ>κ; the supremum approached for this k,t is (k−1)(1−t). Hence for products across individual primes, TV convergence requires log K/log Y→∞. Every sequence with K≤Y^κ has a fixed positive TV discrepancy eventually. The partition stays fixed throughout each limit. This gives a whole power of the physical inverse-window width for each prescribed finite degree.

## Feasible cells and unrestricted complementary probability

The ordinary hit probability is (d|I|+o(1))/Y. Write T=Z−Z_Y for the omitted tail. For p>Y, deleting a marked bit shifts the hit by O(1/Y), and the enlarged full hit probability is O(1/Y) by differentiability. The odds identity yields conditional bit probability O(1/p). Thus E(T|hit)=O(1/(Y log Y)), by Σ_{p>Y}p^{−2}≪1/(Y log Y). The unconditional tail mean has the same bound from the ordinary independent bits. Discard T>1/Y at conditional cost O(1/H), leaving a measure q of mass θ+o(1) on S.

Write z for a complete assignment of A₀, V(z) for its own logarithmic sum, μ₀(z) for its ordinary prior probability and t_i for each unique selected prime. By independence and the hit denominator,
\[
 q(z,t)≤ C μ₀(z)Y^{1−Σa_i}.
\]
Indeed requiring each t_i marked has prior probability ∏1/t_i≤Y^{-Σa_i}, independently of z. Extra constraints only reduce its numerator. A feasible tuple t at z satisfies V(z)+Σw(t_i)∈y+[inf I−1,sup I]/Y. Fix z and every coordinate except i. At most D_i=O_I(1+Y^{2b_i−1})≪Y^{2b_i−1} integers, hence primes, can fill i, by |w′(s)|=1/[s(s−1)]≥Y^{−2b_i}.

For all feasible z one has |V(z)−y|≤C Y^{−a₁}. The μ₀-mass of this set is O(Y^{−a₁}): independently emptying all named bands has ordinary probability tending to ∏a_i/b_i>0, and independently T≤1/Y with probability tending to one. The full ordinary law on this joint event lies in a fixed enlargement of that small ball at y, whose mass is O(Y^{−a₁}) by finite differentiation. This argument bounds the ordinary complement; the comparison complement is arbitrary.

## Product overlap

For a comparison component of weight ρ let v(z) be its complement law and u_i(t_i) its subprobability of a unique mark t_i in block i. If F_z is the feasible tuple set, Hölder gives
\[
 Σ_{t∈F_z}∏_j u_j(t_j)^{(k−1)/k}
 ≤∏_i(Σ_{t∈F_z}∏_{j≠i}u_j(t_j))^{1/k}≤∏D_i^{1/k}.
\]
Each projected sum has at most D_i completions per retained tuple, whose product masses sum to ≤1. Bound the minimum of true and comparison cell masses by their geometric mean with exponents 1/k and 1−1/k. Sum on t and then z. Hölder gives
Σ_feasible μ₀(z)^{1/k}v(z)^{1−1/k}≤(Σ_feasible μ₀(z))^{1/k}≪Y^{−a₁/k}.
Combining bounds gives Cρ^{1−1/k}Y^{−Γ/k}. Subadditivity of min(q,·), Σρ^{1−1/k}≤K^{1/k}, and the discarded tail prove the assertion.

## A finite all-scale arithmetic falsifier

Conditioning the prefix on Z_Y∈y+I/Y gives a finite law at TV distance o(1) from Q. In fact the ordinary full and truncated hit events differ by o(1/Y). The finite hit has probability O(1/Y), since intersecting it with the independent T≤1/Y gives a full hit in a fixed enlarged window. For any fixed δ>0 the portion with T>δ/Y on either hit is O(1/(δYH)), by the conditional tail estimate on the full hit and independence on the finite hit. Otherwise disagreement puts full Z in δ/Y endpoint strips around y+I/Y. Differentiation bounds these strips by O(δ/Y)+o_δ(1/Y), also with closed endpoints. Take Y→∞, then δ↓0.

Consequently the finite weighted mask sum over all e⊆{p:p≤Y}, satisfying Σ_{p∈e}w(p)∈y+I/Y and one mark in each specified band, must equal (d|I|θ+o(1))/Y. Its exact weight is ∏_{p≤Y}(1−1/p)∏_{p∈e}1/(p−1). Without the singleton indicators replace θ by 1. For original ratio windows x+I/Y use F′(x) in place of d; log coordinates introduce O(Y^{-2}) endpoint errors, handled by fixed endpoint strips followed by shrinking them. Rational ratio endpoints give a finite test in rational arithmetic. Any sequence violating that asymptotic excludes a finite positive derivative at the tested center. This supplies a necessary test and leaves the original all-point problem open.

The earlier many-band comparison is W28 tree b3a3e69ca3ef9a5da3da0fdd17c4d9fbe7edfe2a, with single-band sibling 5ff3dc034a6e5ad688d61e328cb0175fe9b10a01. The scale bound here uses actual prime identities, finite spatial fibers and domination by the ordinary complement. The auxiliary command is node verify.cjs.

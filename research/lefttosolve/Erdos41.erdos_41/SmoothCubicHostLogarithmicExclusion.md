# Zero upper logarithmic density inside every asymptotically regular cubic host

Let H⊂ℕ satisfy H(X)/X^(1/3)→c with 0≤c<∞, where H(X)=|H∩[1,X]|. Then
```
lim_{L→∞} sup_{A ordinary B₃} sup_{1≤X<Y, log(Y/X)≥L}
   [Σ_{a∈A∩H, X<a≤Y} a^(−1/3)] / log(Y/X) = 0.
```
A may be finite or infinite and may vary with the window. In particular let F(n) be an eventually injective positive integer sequence with F(n)/n³→b>0; monotonicity is unnecessary. For every ordinary B₃ row A, the indices with F(n)∈A have zero upper logarithmic Banach density:
```
Σ_{M<n≤N, F(n)∈A} 1/n = o(log(N/M))   as N/M→∞,
```
uniformly in the row and in the moving endpoints. This holds for every positive-leading cubic polynomial, with arbitrary integer-valued o(n³) perturbations subject to the stated multiplicity condition. Uniformly bounded multiplicity also suffices, using the host majorant by the parameter counting measure as below.

## Stationary laws without a positive lower envelope

Use the normalized counting measure μ_{D,t}=t^(−1/3)Σ_{a∈D}δ_{a/t} of D=A∩H. The rescaled counting measures of the fixed host converge vaguely to (c/3)x^(−2/3)dx on the positive half-line, by their cumulative distribution functions. The uniform bound on H(T)/T^(1/3) controls compact intervals including the origin. Any subsequential limit of μ_{D_i,t_i} for t_i→∞ is therefore absolutely continuous, even when the finite or infinite B₃ rows vary.

Suppose the displayed upper logarithmic mean were positive. On any dyadic shell [2ʲ,2ʲ⁺¹) its weighted mass is bounded above by 2^(−j/3) times its count and is uniformly bounded. Discarding the two endpoint shells of a long logarithmic interval loses O(1). For a sequence of violating intervals consider the empirical probability laws of μ_{D_i,2ʲ} over the remaining consecutive shell indices. The interval lengths tend to infinity. Uniform compact counting bounds give tightness in the locally finite vague topology, and compactness of the space of probability laws on the resulting compact metrizable closure gives a limiting law Π. Because Sμ(E)=2^(−1/3)μ(2E) maps one shell sample to the next, Π is invariant under this invertible scaling. The finitely many initial scales disappear in the averages. Thus Π is supported on absolutely continuous tangents of the kind just described. A nonnegative continuous compactly supported test function that is ≥1 on [1,2] has strictly positive average against Π. In particular Π is not concentrated at zero.

Every such tangent satisfies the signed bound μ^⊗3{x+y−z∈U}≤2|U| for bounded open intervals U. For distinct z from x,y, the integer signed representation has multiplicity at most two by B₃. The discarded equal-coordinate triples on a compact scaled box contribute O(t^(2/3))/t→0. Product convergence on compact windows and monotone exhaustion prove the bound, as in *StationaryTangents.md*.

The stationary singularity argument extends to invariant laws with no positive lower counting envelope. Here are the details at the step where the lower envelope was previously used. Choose a compact positive interval I=[u,v] with v<2u and a positive R. Let
```
Q_r(μ)=μ^⊗3{0≤x,z≤R, y∈I, |x+y−z|<r}.
```
The shells 2ᵏI are disjoint. Changing scale in all three coordinates and applying the signed bound on (−1,1) gives Σ_{k=1}^N 2ᵏ Q_{2^(−k)}(Sᵏμ)≤4. Stationarity and monotone convergence therefore give finite expected Σₖ2ᵏ Q_{2^(−k)}(μ). By comparison of the geometric sum with 1/|x+y−z|, the local critical cross integral near zero is finite almost surely, for all countably many rational I and integer R simultaneously.

For Π-almost every nonzero μ, every neighborhood [0,ε] has positive μ-mass. Indeed the inverse transformation is also probability preserving and almost every point of this compact metrizable system is recurrent under S⁻¹ (apply Poincaré recurrence to a countable basis). If a nonzero measure had a gap [0,ε], then S^(−k)μ would vanish on each prescribed compact interval for all sufficiently large k and hence converge vaguely to zero. It could not recur to the original nonzero measure.

If such a μ had nonzero absolutely continuous part, one of the rational I above would support a bounded nonnegative nonzero function g, compactly supported in I, with g(t)dt≤μ. The autocorrelation of g is continuous by translation continuity in L² and positive at the origin. For every sufficiently small x≥0, integrating g(y)g(z)/|x+y−z| over y,z∈I and |x+y−z| sufficiently small diverges, by that positive lower bound on the autocorrelation. Integrating x against the positive μ([0,ε]) contradicts the finite local cross integral, with R large enough to contain I. Hence every such nonzero stationary tangent is singular. Our host majorant made almost every tangent absolutely continuous, forcing Π to be concentrated at zero. This contradicts the shell average and proves the theorem.

The proof in fact needs only that the normalized host measures be uniformly bounded on compact physical intervals and that every limiting host measure be locally absolutely continuous on (0,∞), with no possible atom at zero. This allows moving profiles, for example uniformly bounded macroscopic densities on each positive compact interval. The same argument applies to a counting majorant with multiplicity; bounded multiplicity of F permits transferring the resulting physical estimate to index counts.

Finally F(n)/n³→b implies F(n)^(−1/3) is comparable to 1/n and sends (M,N] into a physical interval with logarithmic length 3log(N/M)+O(1), after ignoring a fixed initial segment. Its normalized parameter counting measure converges to (b^(−1/3)/3)x^(−2/3)dx by the same inverse-count squeeze, with or without monotonicity. This gives the claimed index conclusion.

This excludes a regular cubic host as a source of positive lower cubic density through a positive-density subsequence. Exceptional finite scales and positive upper density along extremely separated shells are not decided by this logarithmic mean. No Lean proof of this measure-theoretic statement is claimed.

# Sharp power threshold for real rigidity of random moment stars

Fix ℓ=h+1≥3 and K=F_q with p=char K>ℓ and ℓ∣q−1. For a Bernoulli-θ parameter set S, keep the relations

    ℓ f(z)=Σ_(ζ∈μ_ℓ) f(z+aζ),   a≠0,

whenever every involved site is retained. For every ε>0 and θ≥q^(−1/ℓ+ε), with probability tending to one all real assignments satisfying these star relations are constant. This also holds coordinatewise for torsion-free abelian targets. Conversely if qθ→∞ and qθ^ℓ→0, then with high probability the retained star relations have a nonconstant real solution. The exponent 1/ℓ is therefore sharp for this set of relations. The lower statement does not assert that the other (h+1)-moment relations leave a nonconstant solution.

More precisely, if t≥2 is a fixed integer and

    θ ≥ C_(t,ℓ) (log q) q^(−(t−1)/(tℓ−1)),

then every ordered pair of distinct retained sites is connected by at most t directed steps, where a step takes a retained center to a site in one of its wholly retained packets. A maximum of f propagates along every directed step, proving rigidity. Taking t large gives the upper power threshold. The converse follows by counting: at most q(q−1)/ℓ distinct centered packets exist, so their retained number has expectation at most q² θ^(ℓ+1)/ℓ=o(qθ). Meanwhile |S|∼qθ with high probability. Fewer than |S|−1 real linear constraints cannot reduce the space of solutions to constants.

## A path family joining any prescribed pair

Fix distinct endpoints x,y. Write z₀=x,z_t=y and let the m=t−1 intermediate centers z₁,…,z_m range over K. The path uses the full packets

    z_(i−1)+ζ(z_i−z_(i−1)),    1≤i≤t, ζ∈μ_ℓ.

Exclude the role i=t, ζ=1, which is the fixed endpoint y. The resulting M=tℓ−1 affine forms of the m free variables cover all other required sites except the initial x. All M forms have nonzero linear part. They are pairwise distinct as affine functions: the internal nontrivial roles use two successive variables with different coefficient ratios, the unary roles give a single center, and two boundary forms sharing a variable when t=2 have different affine intercepts after normalizing x=0,y=1. Within either boundary packet the forms' slopes are distinct. There are q^m−O_(t,ℓ)(q^(m−1)) nondegenerate assignments making all M sites distinct and different from x,y, by excluding the finitely many corresponding affine hyperplanes. Each such assignment gives a directed path using retained intermediate sites if those M points are retained.

## Rank of the tested forms

For m≥2, the linear parts comprise one occurrence of each coordinate e_i, an extra ℓ−1 occurrences parallel to each boundary axis e₁ and e_m, and ℓ−1 distinct nonaxis directions on each adjacent pair e_i,e_(i+1). For m=1 the full rank is one and there is no nonzero proper subspace.

In any proper subspace W of the dual variables with dimension a<m, the total number of these roles whose linear parts lie in W is at most ℓa, counting multiplicities. Let I be the indices of coordinate axes lying in W. On each consecutive run of b marked indices the number of supported roles, before considering the unmarked vertices, is b+(ℓ−1)(b−1) plus ℓ−1 for every end of the entire path that the run meets. Because I is proper a run meets at most one end. Its total is therefore at most ℓb. A mixed role with exactly one marked endpoint cannot belong to W. On any edge with two unmarked endpoints at most one mixed role can belong to W, since two nonparallel ones would give both axes. The selected edges of that kind form a forest, so one such mixed form per edge is independent modulo the marked axes, by taking a leaf in each component. They contribute at most a−|I| further roles. This proves the bound. The full-dimensional exceptional subspace of dimension m can contain all M roles.

## Second moment and simultaneous paths

For fixed x,y, let X count nondegenerate paths whose M free sites are retained in an independent Bernoulli-β sample. Its expectation is ≍q^m β^M. Given one path, classify the overlapping paths by the rank a of the roles of the other path that overlap its sites. There are boundedly many choices of roles and of assignments of those roles to the first path's sites. A consistent rank-a assignment leaves at most q^(m−a) possibilities for the second path's variables. If a<m the overlap has size ≤ℓa by the rank computation. For a=m use the full bound M. Normalizing the variance by the squared expectation thus gives

    Var(X)/(EX)² ≤ C_(t,ℓ) [Σ_(a=1)^(m−1)(q β^ℓ)^(−a) + (q^m β^M)^(−1)].

This includes the path itself; disjoint paths are independent. At β=C'_(t,ℓ) q^(−m/M) the first terms vanish and the last is as small as desired since M−ℓm=ℓ−1>0. For every fixed x,y one independent sample succeeds with probability at least one half. Taking more than 4 log₂ q such samples makes failure for any of the q(q−1) pairs negligible. Their union has Bernoulli density at most the stated bound. The argument allows x,y themselves to be arbitrary, and implies the graph conclusion on retaining both endpoints.

The star identity follows from Σ_(ζ∈μ_ℓ)ζ^j=0 for 1≤j≤ℓ−1. These sparse thresholds complement [integral rigidity under random erasure](RandomMomentBalancedFibres.md), which applies without ℓ dividing q−1 but tests different balanced relations at a higher density.

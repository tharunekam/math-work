# Every divisibility chain has finite total genuine outgoing weight

Suppose the ordinary totient-ratio law has bounded upper symmetric density at an interior real x. Use R_A=φ(A)/A>x, T_A=(R_A−x)⁻¹ and q_A=1+xT_A. For a genuinely supplying parent A, sum the true weights V_k(m)=(log m/log T_m)^k T_m/(m log²T_m), k≥0 a fixed integer, over all m=Ap with prime p>P⁺(A) and 0<p−q_A≤T_A. In particular U_m=V_1(m)+V_0(m)/4 is covered. On each dyadic block L≤log q_A<2L take any divisibility chain of distinct supplying parents. Uniformly in that choice,

    Σ_(A on the chain) Σ_(all its genuine children) V_k(Ap)
                      ≪_{x,k} (1+log L)/L.                            (1)

There is no child-horizon cutoff, smoothness condition, or restriction on how many primes a divisibility step adds. In particular every single divisibility chain has finite total outgoing weight and its tail with log q_A≥L is O_{x,k}((1+log L)/L). This strengthens the sublogarithmic estimate for a template with zero changes. The chain may even be selected independently on each block.

## Separation and cost along one chain

Arrange the parents in increasing order of divisibility, A₁|A₂|... with consecutive labels unequal. Their Euler ratios decrease strictly and q_i=q_(A_i) increases. For every prime r|A_(i+1)/A_i, positivity gives

    R_(A_i)(1−1/r) ≥ R_(A_(i+1)) > x,   hence r>q_i.

Also r≤P⁺(A_(i+1))<p≤q_(i+1)+T_(A_(i+1))≤(1+1/x)q_(i+1) for any supplying child of the latter. Consequently

    x(q_(i+1)−q_i)/[(q_i−1)(q_(i+1)−1)]
       = R_(A_i)−R_(A_(i+1)) ≥ R_(A_i)/r > x/[(1+1/x)q_(i+1)].

It follows that q_(i+1)/q_i≥1+c_x on every sufficiently large block, for instance with any c_x<1/[4(1+1/x)]. There are at most O_x(L) parents in a log block. The single-cylinder bound also gives log A₁≥L−O_x(log L), while every step multiplies A_i by more than exp L. In particular log A_i≥iL−O_x(log L).

For subunit v=p−q_i a parent has at most one prime. Its terminal weight is O_{x,k}(1/log A_i), by the uniform individual bound of omitted-primorial-successor-rows.md (blob 875753f5af56c5139f16110d126b74f313790aa6). Summing O(1/(iL)) through O(L) parents gives O((1+log L)/L). This charge uses the actual child no matter how small v is.

For v≥1 the full true row is at most O_{x,k}((1+log L)V_k(A_i)), by the exact kernel and the Brun–Titchmarsh reciprocal bound from the same paper. The first three parent weights are O_{x,k}(1/L). For i≥4, z_i=log T_(A_i)≤2L+O_x(1) and log A_i≥iL−O_x(log L), so V_k(A_i)≪_{x,k}exp(−iL/5), with a sufficiently large starting threshold. Thus all long and short positive offsets with v≥1 satisfy (1) as well. Summing geometric L-blocks proves the uniform tail statement.

## Antichains and changes to a nested prime pattern

For any finite pool of genuinely supplying parents on the block, let w be its width under divisibility, the maximum cardinality of a collection of pairwise incomparable labels. The pool is finite even before a height cutoff because y=P⁺(A)<(1+1/x)exp(2L). By the finite Dilworth theorem it can be covered by w divisibility chains. Thus the unrestricted genuine weight from this pool is at most

    C_(x,k) w (1+log L)/L.                                             (2)

In particular any collection carrying a positive amount b on this block requires an incomparable subcollection with at least b L/[C_(x,k)(1+log L)] parents. The sizes here refer to actual arithmetic labels. The weights used in deciding whether the pool carries b include the full multiplicity of siblings. Neither (1) nor (2) bounds the unrestricted width.

For an arbitrary set S of primes, write S_y for its prefix through y=P⁺(A), and D_S(A) for the product of the primes in the symmetric difference between S_y and the support of A. Fix any particular unsigned integer D. Every qualifying parent with D_S(A)=D has a support on a single divisibility chain: past the largest prime of D the changes to the template have fixed signs determined by membership in S. More precisely if y₁≤y₂ for two matches then their supports agree through y₁, because all prime divisors of D are already at most y₁; above y₁ the second parent follows S. Equal y gives equal support. For each block an arbitrary list of at most K(L) possible edits D therefore contributes at most C K(L)(1+log L)/L. The lists can depend on the centre, horizon and full observed data, and the underlying template can change between blocks.

Consequently D_S(A)≤[log q_A]/[log log q_A]^(2+ε) for any ε>0 implies finite total genuine U and every fixed V_k, uniformly in S. Indeed on L=2^j the number of positive possible integers is O(L/(log L)^(2+ε)), giving the convergent majorant O(j^(−1−ε)). The larger power-radius neighbourhood D_S(A)≤q_A^α, α<1/2, still has the uniform O(1+log log log X) child-horizon bound of nested-prime-template-successor-rows.md (blob 672349c092dee84cf9a066b551c5a6c75b5032fa).

The result removes single-ray sources and thin unions of chains from the actual signed excess. Large-width families of mutually incompatible parent labels are consistent with the estimates. No contradiction to the original finite positive derivative has been obtained.

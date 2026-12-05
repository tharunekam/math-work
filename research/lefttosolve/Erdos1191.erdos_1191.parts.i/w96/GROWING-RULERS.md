# Large Golomb rulers inside the unused differences of a Sidon prefix

Let A be an infinite Sidon set of positive integers. Write A(x) for its counting function and L for the lower limit of A(x) times sqrt(log(x)/x). A finite Golomb ruler is a set of marks for which every positive difference has a unique pair of endpoints.

Suppose L>0. Choose α≥0 and δ>0 such that λ=2−2α−4δ>1. Choose 0≤γ<λ. For an integer t let r=floor(t^δ). For 1≤q≤t^α, let P(q,t) be the maximum number of r-mark subsets of A with these properties.

- The marks of each subset belong to (t^γ, t floor(t^(λ−1))], lie in an interval of t consecutive integers, and are congruent modulo q.
- The sets of positive differences of distinct subsets are disjoint. The subsets themselves can share a mark.

Then

$$
\liminf_{t\to\infty}\min_{1\le q\le t^\alpha}
 \frac{q r^2}{t} P(q,t)
 \ \ge\ \frac{L^2}{16}\log\!\frac{\lambda}{\max(1,\gamma)}.
$$

Thus a positive fraction of *all* multiples of q below t must occur in sets of differences of complete r-mark rulers, even though r grows as a power of t. All these differences are unavailable to the part of A below t^γ, since a second pair cannot realize any of them. The limiting lower bound for the fraction of multiples used is (L²/32) log(λ/max(1,γ)), as each ruler uses r(r−1)/2 labels. The minimum over q permits the families of rulers to depend on q.

## A finite packing

Divide a finite interval into bins of t consecutive integers and then into residue classes modulo q. Consider one resulting cell with k points. For k≥2r² and r≥2, Bertrand's postulate applied to floor(k/(2r)) gives a prime p with k/(2r)<p≤k/r. Choose r columns of the affine plane over the field with p elements. Label rp of the k marks by the grid points in those columns. Each of the p² nonvertical affine lines selects one vertex from each column. Two lines share at most one vertex, so they use disjoint unordered pairs of marks. Distinct pairs throughout the Sidon set have different positive differences. This gives more than k²/(4r²) rulers in that cell.

Cells with k<2r² satisfy k²≤2r²k. Summing over disjoint cells with populations k_{j,s}, total S, and bin totals b_j gives the elementary inequality

$$
4r^2 P(q,t) \ \ge\ \sum_{j,s}k_{j,s}^2-2r^2S
 \ \ge\ q^{-1}\sum_j b_j^2-2r^2S .
$$

The second inequality is Cauchy–Schwarz, with empty residue classes included. Sorting each line's marks by their actual integer values permits arbitrary grid labellings.

## The growing scale

Fix max(1,γ)<σ<λ and 0<c<c'<L. Set F(x)=sqrt(x/log x), K=floor(t^(λ−1)), and J=ceil(t^(σ−1)). Since binom(A(y),2)≤y, we have A(t^γ)=o(F(t^σ)). For all sufficiently large t and all x≥t^σ there are at least cF(x) marks in (t^γ,x]. Retain the first S=ceil(cF(Kt)) of these *tail marks above t^γ*, up to Kt. At every bin index J≤j≤K, the first j bins retain at least cF(jt) marks.

Put v_j=F(Jt)/J up to j=J and v_j=F(jt)−F((j−1)t) after J. They are nonnegative and nonincreasing by concavity and tF'(Jt)≤F(Jt)/J. Their drops occur only where the cumulative lower bound holds. Summation by parts therefore gives Σ b_j v_j≥c Σ v_j² and Cauchy–Schwarz gives Σ b_j²≥c² Σ v_j². For j>J use v_j≥tF'(jt) and

$$F'(x)=\frac{1-1/\log x}{2\sqrt{x\log x}}.$$

Integrating 1/(j log(jt)) from J+1 to K+1 yields liminf Σ v_j²/t ≥ log(λ/σ)/4. Meanwhile q r² S/t tends uniformly to zero, because S=O(t^(λ/2)/sqrt(log t))+1 and α+2δ+λ/2=1. The finite packing inequality gives the stated bound on taking c up to L and σ down to max(1,γ). This argument uses the earlier worker's cumulative energy estimate at the shorter endpoint exponent λ. The shortening pays for the loss in cells too small to hold the affine design.

## Sharper constant

The prime number theorem implies that for each ε in (0,1/2) every sufficiently large x has a prime in ((1−ε)x,x]. Here x=k/r≥2r tends to infinity uniformly over the large cells. Hence p²≥(1−ε)²k²/r² on every such cell. Repeating the argument and taking ε to zero improves L²/16 to L²/4 in the ruler bound and L²/32 to L²/8 in the fraction of labels. The elementary constants above need only Bertrand's postulate.

## A sparse set passes the packing test on polynomial ranges

The [earlier separated Singer-block construction](https://github.com/tharunekam/math-work/blob/8aeafc4bb0cb3e678ee9348449db5f217da91201/research/lefttosolve/Erdos1191.erdos_1191.parts.i/LOCALIZED-BLOCKS.md) supplies one infinite Sidon set of critical lower limit zero with arbitrarily large blocks in [2N,3N) of size M=(1−o(1))sqrt(N). At each stage the full Singer ruler contributes (1+o(1))sqrt(N) marks. At most one mark per old difference is removed, and N can be chosen with the square of the old population o(sqrt(N)). The large empty intervals before successive blocks give the zero lower limit.

For this same set, fix α,δ,γ as above. Choose 1/λ<η<θ<1 with θγ<1. Throughout N^η≤t≤N^θ, the whole block meets both endpoint requirements: t^γ<2N and t floor(t^(λ−1))≥t^λ−t>3N for large N. Partition [2N,3N) directly into J'=ceil(N/t) consecutive bins, then into q residues. Here J'=(1+o(1))N/t uniformly. Cauchy–Schwarz gives Σ k²≥M²/(J'q)≥(1−o(1))t/q. The small-cell loss is negligible uniformly for q≤t^α because

$$
\frac{q r^2 M}{t}=O\!\left(\frac{\sqrt N}{t^{1-\alpha-2\delta}}\right)
=O(N^{(1-\eta\lambda)/2})=o(1).
$$

Use the near-prime affine packing in each large cell. It follows that uniformly over these t and q, P(q,t)≥(1−o(1))t/(qr²). At least (1/2−o(1)) of all positive multiples of q below t can therefore be partitioned into the disjoint gap sets of polynomial-size rulers. With Bertrand alone the corresponding fraction is 1/8−o(1). This leaves arbitrarily wide polynomial ranges on which even this stronger test is compatible with a zero critical lower limit.

The affine intersection and Sidon gap identities are given in W96AffinePacking.lean. The asymptotic and prime-counting arguments in this note are ordinary mathematics. To prove Erdős 1191(i) by this route, one still needs an incompatibility across the required scales for every positive L.

[Previous moving-cutoff estimate](https://github.com/tharunekam/math-work/blob/8aeafc4bb0cb3e678ee9348449db5f217da91201/research/lefttosolve/Erdos1191.erdos_1191.parts.i/EXTENSION-OBSTRUCTION.md)

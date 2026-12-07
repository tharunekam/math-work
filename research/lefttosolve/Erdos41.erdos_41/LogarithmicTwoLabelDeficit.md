# The sharp logarithmic price law for a two-label cubic matching

At cubic order and integer dilation three, the smallest possible unmatched fraction in a two-label partial matching on an N-site B₃ row of diameter at most D N³ is of order 1/log(2+D), as D→∞ and N is sufficiently large in terms of D. Both inequalities hold for every sufficiently large N. The pair of integer labels may depend arbitrarily on the row. This sharpens the inverse-linear finite bound in [EffectiveTwoLabelDeficit.md](EffectiveTwoLabelDeficit.md). It is an extremal finite-profile theorem, not the unrestricted Erdős 41 liminf result.

## A digit-block Fourier inequality

Fix integers d≥3 and h≥2. For m≥1 let E_m⊂{0,…,d^m−1} consist of the m-digit base-d integers all of whose digits are 0 or 1. Set H=d^m, C=ceil(h/(d−1)), and m=2 C 3^(2h). For **any** probability distribution ξ on E_m^k and independent h-tuples of samples X_i,Y_i from ξ, the probability that their sums agree as ordinary integer vectors obeys
```
P(Σ X_i=Σ Y_i) ≥ (2/H)^k .
```
The k digit blocks need not be independent under ξ.

For g(u)=2 sin(2πu)+cos(4πu), one has g(u)=1+2s(1−s)≥1 on [0,1/2], where s=sin(2πu). For every x∈E_m, all fractional parts d^j x/H (0≤j<m) lie in [0,1/(d−1)]⊆[0,1/2]. The function G(x)=Σ_(j<m)g(d^j x/H) is therefore at least m on E_m. Its Fourier coefficients on Z/H have total absolute sum at most 3m and maximum absolute value at most 3. Indeed at each j they occur only at ±d^j and ±2d^j; these supports have distinct d-adic orders across j since d≥3. Collisions within one j do not increase that scale's absolute total beyond 3.

Let r=2h/(2h−1). The coefficient l^r norm of G is at most 3 m^(1/r). For the product of its k copies on (Z/H)^k this bound multiplies. The ξ expectation of the product is at least m^k; Hölder applied to its Fourier expansion yields
```
Σ_(v∈(Z/H)^k) |ξ̂(v)|^(2h) ≥ (m/3^(2h))^k.
```
By finite orthogonality divide by H^k to get the probability that the two h-sum vectors agree modulo H in every coordinate. Each residue vector has at most C^k possible ordinary lifts, since each coordinate lies between 0 and h(H−1)/(d−1)<C H. Cauchy–Schwarz on the lift fibers bounds the ordinary equality probability below by C^(−k) times the modular equality probability. The definition of m now proves the inequality.

## The universal finite deficit

Let F be any integer B_h row of cardinality N, diameter V≤D N^h. Suppose some partial bijection on it uses two labels n_0,n_1 for the affine equations d x−y=n_t and has missing fraction δ. Choose k≥1 with 2^k>2^h h!(2hD+1), put j=mk, and assume N^h≥d^j. Then
```
δ>1/(2mk).
```
If not, at least N−jδN≥N/2 sources start j genuine edges. At a uniform one of these surviving sources record its first j symbols, 0 or 1, in k consecutive m-digit blocks in the appropriate base-d order. Two h-tuples of such sources whose block sums agree produce exactly the same composite numerical label for the full length j. This follows by linearity: each single label is n_0+(n_1−n_0) times its binary symbol, with the n_0 term common to all paths. Therefore the two original h-sums differ by at most hV/d^j, from the terminal sums in an interval of length hV.

For uniform surviving roots each h-sum integer has probability at most h! 2^h/N^h by B_h. Conditional on one tuple, the probability of the described near-coincidence is at most (2hV/d^j+1) h! 2^h/N^h. The digit-block inequality gives the reverse bound (2/d^m)^k. Multiplying by d^j yields 2^k≤2^h h!(2hD+1), the desired contradiction. Total ordered edges in two fixed labels may replace the partial matching at a cost of at most two records. The result holds uniformly in the two labels, with no width-separation step.

## Cubic lower constructions at every cardinality

Use the finite cubic Artin–Schreier charts of [MinimumCubicDilate.md](MinimumCubicDilate.md) with q=3^a sites and V=q³−1. Choose the compatible unit dilation giving the uniform ternary digit-process limit. The permutation x↦3x modulo V has labels 0,V,2V. Mark a site as good when its outgoing carry is 0 or 1. For each fixed L, the proportion of sites starting L consecutive good edges tends to (2/3)^L as a→∞. Hence at least ((2/3)^L/2)q sites belong to runs of at least L good letters for all sufficiently large a. Complete cycles having fewer than L sites account for at most Σ_(i<L)(3^i−1) vertices, since each period-i site solves (3^i−1)x≡0 modulo V.

Partition each long good run into disjoint consecutive pieces of L sites, losing at most half its sites to rounding; the same applies after a cut of an entirely good long cycle. At least (2/3)^L q/5 sites are now in complete pieces when q is large enough. For any sufficiently large prescribed N choose a power of three with 6(3/2)^L N≤q<18(3/2)^L N. There are enough pieces to keep exactly N sites using floor(N/L) complete pieces and at most one shorter prefix. Internal successors give a genuine partial matching with the two labels 0,V, covering at least N−ceil(N/L) sites. The retained row is B₃ and has diameter <18³ (3/2)^(3L) N³. Thus all sufficiently large N admit deficit ≤1/L+1/N at that price. Choosing L a fixed positive constant times log D establishes the matching O(1/log D) bound. The all-order lower inequality and this attained cubic upper have absolute but unoptimized constants.


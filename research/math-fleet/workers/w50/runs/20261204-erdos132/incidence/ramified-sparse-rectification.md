# Ramified residue characteristics growing faster than the configuration

Consider finite planar sets realized in complex fields carrying discrete valuations fixed by conjugation, with residue characteristic p≥5 and trivial conjugation on the residue field. Write n for the site count and R for the canonical rare-distance count. No coordinate-height restriction is imposed. The objects called occupied depth, parent and child below are the usual consecutive nontrivial splits of the finite ultrametric digit tree; all depth labels are considered globally across the configuration. The signed leading difference at a depth is well-defined up to sign and is fixed by the actual Euclidean distance, as explained in signed-difference-three-step.md.

**Claim.** Along any such sequence with n→∞ and p/n→∞, necessarily R→∞. The fields, residue degrees, and primes are allowed to change. In the stronger range p>8^n there is the explicit bound n≤2^R.

## A bounded rare count forces small difference sets and few geometric progressions

At a fixed depth, let T be the set of occupied nonzero signed digit differences, that is classes modulo δ∼−δ. Keep only the actual elements of T. Join two of them when one is three times the other. Since multiplication by 3 is a bijection of the full signed alphabet, its induced graph is a disjoint union of paths and cycles, including isolated vertices. The largest Euclidean length on each connected component is rare by the three-step criterion: its signed grade δ has no competitor of signed grade 3δ longer than it. Lengths from different components or depths are different. Thus the total number of components, over all depths, is at most R. In particular there are at most R occupied depths.

Let M be the size of the largest parent block at this depth. There are at most n(M−1)/2 unordered site pairs of the given depth, by summing the within-parent pair counts. Every grade which contains no rare length contributes at least n+1 pairs, and at most R grades contain rare lengths. Consequently |T|≤R+M/2. This bound involves all parent blocks together, including sparse blocks.

## Rectification when p/n→∞

Argue by contradiction along a subsequence with R≤r constant. Pass to a further subsequence with the number of occupied depths fixed. Start at the bottom with singleton children. We show inductively that bounded child sizes at a depth imply bounded parent sizes there. Suppose all child sizes are at most m, while the largest parent has M→∞ on a subsequence. Let X be its set of occupied child digits and b=|X|. Then M/m≤b≤M. Every difference in X−X belongs to an occupied signed grade or is zero, so |X−X|≤2|T|+1≤2r+M+1=O_m(b).

View the finite span of all the occupied digits at this depth as an 𝔽_p-vector space. A uniformly chosen linear functional into 𝔽_p has expected number of colliding unordered pairs at most b(b−1)/(2p)=o(b). Select one functional with at most this many collisions. Its image Y has |Y|≥b−o(b), |Y−Y|=O_m(|Y|), and |Y|/p→0. Theorem 1.2 of Green and Ruzsa gives an affine dilation of Y lying in an integer interval [0,s] modulo p, with s=o(p). Its definition of diameter is precisely minimal arithmetic progression length; shrink the interval so that both endpoints are occupied. Theorem 1.2 directly permits bounded difference sets, not just bounded sumsets. See B. Green and I. Ruzsa, Sets with small sumset and rectification, Bulletin of the London Mathematical Society 38 (2006), 43–52, https://arxiv.org/abs/math/0403338 and https://doi.org/10.1112/S0024609305018102 .

One endpoint of [0,s] has at least (|Y|−1)/2 distinct positive differences in [s/2,s] to other points. Choose one original site digit for that endpoint and for each of the other points. The resulting signed grades in T are distinct for large n, since the chosen projected absolute differences are distinct and s<p/2. A path going forward j steps in the multiplication-by-three permutation from one selected grade to a different one would give 3^j a≡±b′ mod p for two integers a,b′∈[s/2,s]. For 1≤j≤L with 3^L s<p−s this is impossible: 3^j a≥3s/2>s, and 3^j a<p−s excludes the negative residue as well. Here L→∞ because s=o(p). Reversing a path merely interchanges its endpoints. Therefore each path or cycle component containing k selected vertices uses at least (k−1)L vertices, and the total selected count is at most r+|T|/L. This is o(b), since |T|=O_m(b), contradicting at least (|Y|−1)/2 selected grades. Thus parent sizes remain bounded. Induction reaches the root, contradicting n→∞.

## A quantitative version of the induction

Fix r≥1. Set B=[12(r+1)]^r and K₀=4B. Choose a constant C_r≥2 such that for every 0<α≤1/C_r,

    α ≤ (16K₀)^{−12K₀²},
    12 α^{1/(4K₀²)} √log(1/α) < 1/(2·3^{4B}).

Such a C_r is effective, depending only on r. This is the dependence in Green–Ruzsa Theorem 1.2 for rectifying diameter ≤12α^{1/(4K²)}√log(1/α)·p. The finitary inference here is: if R≤r and p≥C_r n then n≤B.

To see the constants, suppose child sizes are ≤m with 1≤m≤B. If M<2r+1 there is nothing to show. Otherwise, for the largest parent's b digits, p≥n ensures one projection with b′≥b/2 distinct images. Take the random functional on the finite span of every occupied digit, hence all the global 3-orbit paths are in its domain. The image difference set has size ≤2r+M+1≤2M, and the ratio to b′ is at most 4m≤K₀. Its density α=b′/p≤1/C_r. The preceding progression bound gives s/p<1/(2·3^{4B}). For b′≥2 the selected distant half supplies at least b/4−1/2 distinct signed grades. No directed path between two of these grades has between 1 and 4m steps: after that many multiplications by three the positive integer representative remains <p/2, but already after one multiplication it exceeds s. An induced path component containing a chosen sequence has at least 4m edges between successive selected vertices; an induced cycle can be cut at one selected vertex and the same weaker estimate used. Counting all components yields

    b/4−1/2 ≤ r + |T|/(4m) ≤ r + r/(4m) + b/8.

Consequently b≤10r+4 and M≤12(r+1)m. If b′≤1 the same latter bound is immediate. Starting at singleton leaves and iterating at most r times yields B. This confirms all constants are independent of residue degree and field discriminant.

## Elementary explicit bound for p>8^n

At each fixed depth, introduce one variable X_i for every site digit (using ≤n variables across all parents). Add each signed linear relation X_i−X_j=±(X_a−X_b) and X_i−X_j=±3(X_a−X_b) that holds among actual within-parent digit differences in the residue field; retain sign consistently with the actual equality. Repeated indices combine coefficients. The resulting integer matrix has row ℓ₁-norm at most 8. Every nonzero integer minor has magnitude at most 8^n by Hadamard's inequality. The same bound applies after appending any row expressing equality of two digits. Hence the ranks of the matrix and of every such augmented matrix are unchanged upon reduction modulo p when p>8^n.

For each occupied pair of distinct digits, the original residue differences witness that the equality row is not in the row span modulo p (if necessary take any one 𝔽_p-coordinate where the digit difference is nonzero). Rank preservation then shows that the corresponding rational linear solution space is not contained in that equality hyperplane. Choose one rational solution avoiding all these finitely many hyperplanes. Within each connected component of T, the signed rational differences it represents have equal 2-adic valuation, because adjoining or removing a factor ±3 leaves that valuation fixed. If that valuation is k, the kth binary digit separates the endpoints of every edge belonging to the component: partition the rational numbers by cosets of 2^kℤ₂ and, inside each, use the two cosets of 2^{k+1}ℤ₂. Choose the coordinate separately at each component. The resulting bits separate every pair of distinct sites at its first differing depth. There are at most R component coordinates. This proves n≤2^R.

Both estimates are conventional deductions. Neither covers the full intermediate regime in which p is at most a constant multiple of n but is too large for the fixed modulus bound to imply growth.

# All offsets in every fourth-or-finer dyadic stationary-center block

Let N=2^k, k≥2. For q≥1 and **every** 0≤t<N, the true stationary singleton bit satisfies

    c(qN+t)=c(t) XOR I_q(t) XOR E_k(q,t),

where I_q(t) is the strict-interior adjacent-pair parity of THUE-MORSE-CENTER-BLOCKS.md (source sites −s+3≤j≤s−4), and the complete explicit phase is

| offset t | E_k(q,t) |
| -- | -- |
| 0 | 1 XOR τ(q) |
| 1 | τ(q−1) XOR (k mod 2) |
| 2,…,N−1 | τ(q) |

Here τ is binary digit-sum parity. At q=0 both the source and its phase are empty. Thus **fixed N=4 already suffices on the entire time axis**; each residue track has a balanced known Thue–Morse sign or its one-index translate, multiplied by its actual strict-interior sign. No block edge error and no outer scale limit occur.

## Disjoint physical sources, including short initial rows

For s≥2 the first three adjacent pairs from the left have weights (1,0,0), as the first three cells are (1,1,0). The first three pairs from the right have weights (s mod 2, s mod 2, [s mod 4=3]). At s=1 the two actual pairs are both black and are already represented, once each, by those first two right pair terms; at s=0 all physical pairs are zero. At s=2 the two overlapping interior-facing candidates have weight zero. Thus the following four weighted rays give the disjoint true border for all ages: x=−s with weight [s≥2], x=s−1 and x=s−2 with weight [s odd], and x=s−3 with weight [s≡3 mod4].

First take the left-ray weight to be 1 at every age, postponing the two tiny corrections at s=0,1. Use the common coefficient test H=qN+t−1, with factors X and X² for the first two right rays and X³ for the last one. Put P=1+X+X², Q_q(Z)=Σ_{a=0}^{q−1}(1+Z+Z²)^a and let D_b(X) be

    Σ_{u=0}^3 P^(3−u) [1 + ((b+u) mod 2)(X+X²) + [b+u≡3 mod4]X³],

where brackets inside the polynomial are F₂ bits. The preliminary total phase is the coefficient of X^H in

    Q_q(X^N) X^(N−4) Σ_{v=0}^{N/4−1} X^(4v) D_(t mod 4)(X).

This follows from the four-time-period factorization in THUE-MORSE-CENTER-BLOCKS.md, including the corrected X shift for each ray. The D masks, little-endian by exponent, are exactly 8,296,168,584. In each D_b exactly one nonzero exponent h has h≡b+3 (mod4), the respective values h=3,8,5,6. Therefore t+3−h is a multiple of 4 in [0,N−4] for every offset except t=1, when it equals −4. In the regular case the multiplier is [Z^(q−1)]Q_q=τ(q). At t=1 it is [Z^(q−2)]Q_q=1+τ(q), since (Z+Z²)Q_q=(1+Z+Z²)^q+1 and the central coefficient of the latter power is one. This includes q=1 with [Z^(−1)]Q_q=0.

## The two transient corrections

At t=0 the age-zero left-ray term has unit central coefficient in P^(qN−1). The spurious age-one term has coefficient at distance one from center in P^(qN−2); it vanishes since qN−2 is even. Thus t=0 toggles the preliminary τ(q). At t=1 only age one is spurious: its coefficient is η(qN−1), where η(n)=[X^(n+1)]P^n. Frobenius gives η(2r)=0, η(2r+1)=1+η(r), by central-coefficient parity. Hence η(qN−1)=v₂(qN) mod2. Adding this to 1+τ(q), and using τ(q−1)=1+τ(q)+(v₂(q) mod2), gives the displayed τ(q−1)+(k mod2). All other ages already use the actual masks.

The homogeneous signal is c(t) since t<N and every nonzero scaled displacement in P^(qN) has absolute value at least N. The identity follows by pointwise iterating Rule 150 with the true nonlinear forcing. This is a mathematical proof of a stationary-center formula. It does not control the parity distribution of its interior sources.

## Complete-prefix comparison

For L=2BN, B≥1, pair q=0 with 1, 2 with 3, and so on at offsets t≠1. All known phases alternate in each pair except possibly the first pair at t=0 (the q=0 phase is empty). At t=1 use pairs (1,2),(3,4),…,(2B−3,2B−2), leaving two endpoints. Denote by M'(B,N) the number of unequal interior parities on the pairs with opposite known phases. Then |S(2BN)|≤2M'(B,N)+4, where S is black minus white count. The single exceptional t=0 pair costs at most 2, and the two unpaired t=1 endpoints cost at most 2. This is exact at any fixed N≥4 with no missing fraction of offsets. The signed version counts the difference between the black–black and white–white pairs. Numerical data in SIGNED-INTERIOR-DISCREPANCY.md motivate retaining the signed version.

The independent program constructs unrestricted physical rows and all Green rows, deduplicates actual boundary pairs as sites, and checks every offset at k=2,3,4,5,6 and q=0,…,20 (2604 total boundary checks). It also verifies the full raw interior parity against the actual center in 620 cases. The generic Thue–Morse Green recursion has a separate pinned Lean source ThueGreen.lean. No all-offset formal-kernel result is claimed in this note.

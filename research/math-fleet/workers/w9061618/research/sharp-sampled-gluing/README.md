# A sharp asymptotic supply threshold for finite Sidon extensions

Let the old block have m points. In separated sum bands, an arbitrary upper Sidon block of n points has a subset of at least s² points compatible with the old block whenever 1 ≤ s ≤ m and 3ms ≤ 2n.

For 2s ≤ m, take a uniformly random 2s²-subset. The exact pair incidence bound gives C(m,2) C(2s²,2) ≤ s² C(n,2), so one sample loses at most s² upper endpoints. For m ≤ 2s the original deletion theorem suffices, since m²+2s² ≤ 3ms and 2C(m,2) ≤ m². The first proof is in `../SharpSampledGluing.lean`. Its two declarations still require a native checker receipt.

## Why a uniform coefficient below 3/2 fails

Take s=m. Choose the lower Sidon block P as m distinct powers of two. Its e=C(m,2) positive differences are distinct. In an upper Sidon block, realize each old positive difference on a separate pair, then add m²−e−1 isolated points. The resulting n=m²+e−1 points contain a matching of e conflicts, so every compatible subset has at most n−e=m²−1 points. The ratio n/(ms) tends to 3/2 as m grows.

Here is an explicit simultaneous realization. Let H be the largest lower difference and let B=2H+1. For each positive difference d in P, make one pair {B4^i, B4^i+d} on its own index i. Give each singleton one additional index and use only its anchor B4^i. The anchor differences 4^j−4^i for i<j are positive and have unique ordered endpoints, as their 2-adic valuations recover i. Different anchor differences are separated by at least B, while their perturbations vary across an interval of width 2H. For fixed i<j, the possible perturbations 0,d_j,−d_i,d_j−d_i are distinct because nonzero pair offsets are positive and distinct. The within-anchor differences are precisely the e lower differences and are smaller than every cross-anchor difference. Thus the upper block is Sidon and its forbidden pairs form exactly the proposed matching. A sufficiently large translation puts the upper block in separated sum bands without changing any of its differences. The lower-bound argument in this paragraph is mathematical and has no Lean receipt yet.

The accompanying independent exact-integer replay checked 131,584 parameter triples for the sampling inequality and both extension cases. It checked all 774,003 upper unordered pairs in the explicit matching obstruction for m=1,…,20. The m=20 upper block has 589 points and maximum compatible subset size 399, one short of 20². The JSON dataset was generated with an independent BigInt implementation; `python3 check.py` is a reproducible reference implementation.

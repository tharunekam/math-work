# Heavy-star sparse halves through independence 39/100

On the 11-vertex Vega16 induced subgraph of mask 16342, let nonnegative real weights sum to one. If every independent set has weight at most **39/100** and the total on {4, 9, 12} is at least **1/2**, then a dominated half-weight of mass 1/2 has ordered edge energy at most **1/25**. This extends the previous bound of 31/80. The transfer applies to each of the six maximal source rows whose pushed weight has this support and heavy set. [Earlier proof](../star-alpha31-80/README.md) · [Source maps](../README.md)

The two star-preserving automorphisms order weights 9 and 12 and then weights 8 and 10. The 15 maximal independent sets give the independence constraints. The certificate partitions the oriented polytope along 33 rational hyperplanes. On two leaves it gives a fixed rational half, and on ten it gives an independent set plus a partially filled pivot, using the same arguments as in the earlier proof.

The remaining 22 leaves carry an affine choice of half. Write a for the 0–1 indicator of a set I, p for an outside pivot, M for the adjacency matrix and v for the indicator of I∩N(p). Two linear certificates prove w(I) ≤ 1/2 ≤ w(I)+w(p). The witness takes w on I and assigns 1/2−w(I) at p. Its ordered energy is

```text
wᵀKw + vᵀw,   Kᵢⱼ = Mᵢⱼ aᵢ aⱼ − aᵢ vⱼ − vᵢ aⱼ.
```

The leaf gives rational lower and upper bounds for the coordinates in I. Write c for their midpoints and r for their half-widths. Coordinates outside I have zero coefficients. Expanding about c, the verifier bounds the energy by

```text
max[(2Kc+v)ᵀw] − cᵀKc + ∑ᵢⱼ |Kᵢⱼ| rᵢ rⱼ.
```

A rational dual certificate bounds the linear maximum on that leaf. The resulting upper bound is at most 1/25. Every inequality multiplier and coordinate slack is nonnegative. One unrestricted multiplier uses total mass one. The two closed sides of each split exhaust their parent.

Run `python3 -I verify.py` and compare stdout with `receipt.json`. The verifier uses only exact Python rational arithmetic. The JSON certificate is zlib-compressed and base64-encoded. Its uncompressed SHA-256 is `70bbd9af33e146b86ff06d7983ef2e86b374ac12c6921ca3d43c59e063a9bf7e`. This result leaves the range **39/100 < α ≤ 2/5** in the general donor obligation. [Verifier](verify.py) · [Certificate](certificate.json.zlib.b64) · [Receipt](receipt.json)

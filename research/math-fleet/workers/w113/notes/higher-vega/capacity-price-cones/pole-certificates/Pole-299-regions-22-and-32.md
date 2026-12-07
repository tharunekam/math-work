# Two further full-dimensional cones of original Vega16 representative 299

Every normalized capacity vector in either of the original first-level pulling cones on rows 22 and 32, using the canonical apex 615, admits a half of unordered edge mass at most 1/50. Together with the earlier row 31 this proves three of the ten complete first-level regions in original price representative 299. Every boundary face of each stated region is included.

| Original facet | Physical generators | Positive policies | Exact polarized inequalities | Compressed certificate SHA-256 |
|---:|---:|---:|---:|---|
| 22 | 909 | 47 | 413,595 | 4ad81c7eaf956afca1027f39dc5b9fcdb89d271d684e4da76de950ed046aeaeb |
| 32 | 893 | 176 | 399,171 | 62a8d057538b45dcf0b27d5f4d093291cddac33ff3be4fcfb32a092f7c6d61ea |

Each certificate reconstructs the 5,638 original rays of the cone at physical support mask 192, selects the correct facet and actual apex, and checks rank sixteen. For every positively weighted policy and each ray it independently checks all sixteen coordinate bounds and the exact half-mass constraint. It then computes every coefficient of the polarized quadratic energy using integer multiplicities and exact physical adjacency. Each least slack is zero. The complete integer multiplicities are preserved in the JSON files. The decompressed certificate SHA-256 values are 8a55934c5f02409025181ce6c88150b72497f7af09e021e8df8d4e73926bf94c and 28c3808b9dbdc6ff3e1a4a4c4af8538ca094438ca5b1bad0c9fbf437820afbbe respectively.

For any nonnegative linear combination of the physical generators, take the same linear combination of the admissible halves attached to each individual policy. These are feasible physical halves for the combined capacities. Multiplying the verified polarized inequalities by the products of the ray coefficients bounds the positive mixture of their costs by 1/50 of squared total mass. At least one policy attains this bound. All assertions are invariant under normalization.

The graph reflection interchanging rows 31 and 32 also interchanges the apex rays 615 and 616. Hence the earlier row-31 certificate did not supply the canonical row-32 claim; the second packet above proves the actual canonical cone independently. Both reflected cones with apex 616 inherit their corresponding reflected bounds as well.

From this directory run the checks on the literal base64/gzip input:

    node verify-pole-original-large-literals.mjs 299 pole-299-facets-22-exact.json.gz.b64
    node verify-pole-original-large-literals.mjs 299 pole-299-facets-32-exact.json.gz.b64

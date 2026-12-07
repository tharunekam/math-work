# Three further full-dimensional regions of the original Vega16 pole cone 297

In the original physical pulling decomposition of representative 297, the half-mass minimum is at most 1/50 throughout each entire first-level region with row 15, 16 or 29. The three regions have projective dimension 15. They join rows 22 and 30, proved separately, giving complete finite certificates for five of the ten initial regions.

| Original first-level row | Physical rays (including the pulling apex) | Positive policies | Checked unordered ray pairs, including the diagonal |
| --- | ---: | ---: | ---: |
| 15 | 1,118 | 48 | 625,521 |
| 16 | 938 | 16 | 440,391 |
| 29 | 887 | 85 | 393,828 |

For each policy k and original ray v_i the packet records a literal doubled half h_ki with sum equal to the mass W_i of v_i and 0≤h_ki≤2v_i coordinatewise. Its positive multiplicity is the decimal integer u_k. Let A denote the adjacency matrix of the original labeled graph. The exact integer comparisons are

    25 Σ_k u_k h_kiᵀ A h_kj ≤ 4 W_i W_j Σ_k u_k.

For nonnegative cone coefficients t_i, multiply by t_i t_j and sum. Each policy yields the physical half Σ_i t_i h_ki/2 of Σ_i t_i v_i. Dividing by eight and normalizing shows their multiplicity-weighted average unordered energy is ≤1/50, hence at least one policy attains the bound. Each row's least integer residual was zero. These certificates assert the weak bound including their boundary.

Python independently assembled the integer multiplicities from the active linear equalities and verified all capacities and coefficients. The published Node replay independently reconstructs the original physical cone and its pulling apex, requires the identical ordered ray list and full rank, checks each literal capacity and half sum, and verifies every polarized pair via BigInt. From this directory run:

    node verify-pole-297-large-weights.mjs pole-297-facets-15-exact.json.gz.b64
    node verify-pole-297-large-weights.mjs pole-297-facets-16-exact.json.gz.b64
    node verify-pole-297-large-weights.mjs pole-297-facets-29-exact.json.gz.b64

The packets contain real doubled physical halves for every listed ray, including policies that change their selected endpoint from ray to ray. The associated replay JSON files retain the full multiplicity sum and least residual for each case.

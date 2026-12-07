# Physical sparse halves in four further Vega16 pole cones

The source is the capacity-price forest for the unrestricted Vega16 weights at commit `257a0922e492ab0989241063150ef18383086b15`. The common maximum independent neighborhood is the bit mask 27136. Each row below proves the bound β(w) ≤ 1/50 for every normalized nonnegative weight vector in the indicated closed, full-dimensional pulling cone. The cone flags use the original equality rows and the deterministic apex rule in the verifier. Distinct flags listed for the same representative have disjoint relative interiors.

| Representative | Full-dimensional cones | Polarized inequalities |
|---|---|---:|
| 297 | [30,22], [30,31], [30,32] | 27,867 |
| 298 | [16], [31], [32] | 4,001,277 |
| 299 | Ten cones inside [31], recorded in the certificate | 163,908 |
| 300 | [34], [35] | 1,495,819 |

For 297, the separately published [30,24] proof adds 12,880 inequalities, for 40,747 across the four known cones. Its certificate is in commit `dd758248cc1a316f3daca18a9a8d71b3619e4536`. For 298 the three cones have 2,534, 888 and 888 generators, respectively. On [16], the minimum of the 3,211,845 normalized polarized gaps is 1/2916, at ray pair (9944, 8695). Hence this entire cone satisfies β ≤ 1433/72900. The 1/4-Lipschitz bound for the physical sparse-half minimum also covers its full L1-neighborhood of radius 1/729 at threshold 1/50. For 299, nine cones admit selectors in the fixed physical catalog. Cone [31,18] uses 18 explicit half tables of total multiplicity 28 on 200 generators, giving 20,100 of the inequalities in that row. For 300 the two cones have 1,232 and 1,213 generators. Each uses eight selectors.

## Certificate argument

A generator with integer capacities ρ of total mass W is supplied with one physical half per policy. Its doubled half h has integer entries satisfying 0 ≤ h ≤ 2ρ and sum(h) = W. The physical half at the normalized generator is h/(2W). Interpolating these normalized halves with the convex coefficients for a normalized capacity vector stays feasible and has mass 1/2. For each unordered pair of generators the verifier bounds the corresponding polarized coefficient of the mixture's quadratic edge energy. All such coefficients are at most 1/50. The convex interpolation therefore has mixture-average energy at most 1/50, so one physical half in the mixture has energy at most 1/50.

The verifier reconstructs the original graph, the generators, and each declared face flag. It checks the full rank, apex ancestry, integer half-mass identities and signed cross-coefficients. Floating-point discovery is unnecessary for replay.

## Replay

From this directory, run the 297 verifier on each of its three certificate files and replay the other representatives by number.

```sh
node verify-pole-297-assignment.mjs pole-297-facets-30-22.json
node verify-pole-297-assignment.mjs pole-297-facets-30-31.json
node verify-pole-297-assignment.mjs pole-297-facets-30-32.json
node verify-pole-physical-cells.mjs 298
node verify-pole-physical-cells.mjs 299
node verify-pole-physical-cells.mjs 300
```

The other cones in these four representatives remain open. The separate whole-cone results apply to representatives 296 and 301.

# The near-maximum clique census of a saturated Ramsey graph

`SaturationCensus.lean` combines the separately verified graph-extension
and finite pattern-cover modules. Its main finite conclusion is

\[
 M_{R,n}(G)+M_{B,n}(G)\ge 2^n
\]

for every red/blue graph `G` which avoids monochromatic `(n+1)`-cliques
and admits no one-vertex extension preserving avoidance. The theorem
counts red and blue `n`-cliques separately; this handles `n=0` and `n=1`
without a false disjointness assumption on the two families.

## Reason for the bound

Every assignment of red neighbors `A` to a new vertex would produce a
forbidden clique, so either `A` contains a red `n`-clique or `A` is
disjoint from a blue `n`-clique. On `N` old vertices each such `n`-clique
blocks at most `2^(N-n)` of the `2^N` assignments. The verified uniform
cover lemma divides the total assignment count by that common factor.

At order `R(n+1,n+1)-1`, adding a vertex reaches the exact Ramsey number.
The formal proof uses `Erdos77Bounds.diagonalRamsey_property_of_card`
and `le_diagonalRamsey` to establish the hypothesis. It also invokes
`exists_critical_graph`, yielding actual witnesses at every parameter.

Conversely, fewer than `2^n` near-maximum cliques guarantee that some
assignment remains available. The last theorem returns a graph on
`Option V`, explicitly preserving **all** old adjacencies and avoiding
the forbidden clique in each color.

## Checked theorem interfaces

Namespace `Erdos77Saturation`:

- `pow_le_clique_count_of_no_extension`: local extension saturation.
- `pow_le_clique_count_of_no_larger_graph`: universal next-order obstruction.
- `pow_le_clique_count_of_ramsey_card`: a next-order exact Ramsey threshold.
- `diagonal_critical_clique_count`: every avoider on the exact critical order.
- `exists_diagonal_critical_clique_count`: existence of a critical witness.
- `exists_extension_of_clique_count_lt`: an admissible neighbor assignment.
- `exists_graph_extension_of_clique_count_lt`: a larger graph retaining every
  old edge and avoiding both forbidden cliques.

The module imports only `ExtensionPatterns` and `PatternCover`; the former
imports the frozen `Support` module. It has no additional mathematical
assumptions about the Ramsey growth rate.

## Fresh verification

`verify_saturation.py` reused the accepted `PatternCover.olean`, exported
the unchanged checked `ExtensionPatterns` source, then checked and exported
`SaturationCensus` in a separate fresh process. The stages ran sequentially.
The integrated check exited zero in 50.36 seconds, with zero warnings or
errors and seven audited endpoints. Every endpoint depends only on
`propext`, `Classical.choice`, and `Quot.sound`.

| Item | SHA-256 |
| --- | --- |
| `SaturationCensus.lean` | `646e20c7c3398378949724d9788068ea4f096f9e69b8d5acb65f14c1319c3198` |
| `SaturationCensus.olean` | `a04017720dde7bcf2bcaa91053aa07d510c47b23c3320fe76aa1405a5e8a154c` |
| `ExtensionPatterns.lean` | `75f3466399c52d0110dd66e2b25474edaf24d980b95419891d1f5dc7863783fc` |
| `PatternCover.lean` | `4036a88bac3b2bf5ffe71c523ef581423793571d54683b78555457a207c7e667` |

The canonical receipt is `SaturationCensus.receipt.json`, and the complete
checker output is `SaturationCensus.log`. `checkpoints/saturation_census_m1/`
contains the exact integrated source, both immediate dependency sources,
the fresh receipt and the complete log.

This lower bound isolates one feature of genuine criticality absent from
the exponential-order mixed-pin countermodel: that example has fewer than
`2^(k-1)` near-maximum cliques and is therefore extendable. A census lower
bound does not provide the upper bound or sufficiently large retained
subgraph needed to prove the original Erdős 77 convergence theorem.

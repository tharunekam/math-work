# Exact balanced lattice-mask search

Status: finite construction diagnostics, not an asymptotic theorem and not a root solution.

Updated 2026-12-04T21:52:25Z.

The accompanying JavaScript and JSON preserve every coordinate and every squared cross distance. All configurations have exactly n points of each color, with 2n distinct integer lattice points. After the search, a second direct coordinate enumeration independently checked every saved palette, without using the search's precomputed distance table.

## Searches

The first search starts with A={(2i,2j)} and B={(2i+1,2j+1)} in a 2m by 2m window, n=m². It runs 60,000 deterministic proposals per seed, with seeds 661 and 17661. Proposals either move a point into an empty location or exchange opposite-color points. The only improvement found is n=9, from six to five squared cross distances. Searches at n>=64 accepted zero proposals: these runs are trapped at the initial parity pattern and provide no evidence about other configurations.

The second search starts with the n closest points of each checkerboard parity to a fixed center. It uses a (2m+2) by (2m+2) window and 24,000 proposals with seed 661. Each move preserves the color's parity. This removes the parity barrier in the first search and starts with a compact configuration. No saved best count improved on this compact initial state.

| n per color | Initial parity-disk count | Best count found | D sqrt(log n) / n |
| ---: | ---: | ---: | ---: |
| 9 | 5 | 5 | 0.823502115 |
| 16 | 7 | 7 | 0.728485285 |
| 36 | 17 | 17 | 0.893925390 |
| 64 | 30 | 30 | 0.955937803 |
| 100 | 43 | 43 | 0.922765391 |
| 144 | 61 | 61 | 0.944359557 |
| 256 | 103 | 103 | 0.947447127 |

In particular, n=16 has seven squared cross distances: 1, 5, 9, 13, 17, 25 and 29. The JSON contains the exact 32 points. This is only a finite example; the small normalized ratio at n=16 does not imply an asymptotic improvement.

## Interpretation

These searches are heuristic and are not exhaustive optimality certificates. Accepted-move counts alone are not a quality guarantee: high-temperature excursions can move to broad plateaus, after which the algorithm restarts from the best saved state. The result is a collection of exactly verified finite configurations, together with a documented failure of this search to find a new large-n mechanism.

A fixed periodic color pattern in a growing regular window is already covered by earlier arithmetic counting analyses. A useful next construction must establish a complete cross-palette bound that beats the lattice scale as n grows; a small finite constant or many repeated unit distances does not do so.

## Reproduction

Files:
- balanced-lattice-mask-diagnostic.js: deterministic full search and independent direct-palette verification. It can be run with Node.js.
- balanced-lattice-mask-diagnostic.json: all 21 configurations, seeds, steps, accepted counts, improvements, point lists and exact squared-distance lists.

The recorded computation ran the two function bodies and the stated parameter loops in the tool's JavaScript V8 execution environment. The direct-coordinate verification checked all 21 outputs. No Lean verification is claimed for this diagnostic. The separate 238-declaration helper source and its clean pinned Lean receipt remain unchanged. The exact Erdos661.erdos_661 root has one pending proof hole.

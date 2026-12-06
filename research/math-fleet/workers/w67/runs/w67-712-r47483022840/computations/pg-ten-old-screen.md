# Old-row feasibility screen of the ten-defect hereditary roster

The input is the decompressed pg-ten-hereditary.stdout.bz2 (raw Git blob 292f6bf82754c5b778504ef4ce7f92271aba7040). At most 15 non-PG old triples are available. The program builds all residual old five-sets whose PG triples are all missing, and projects each of the 234 noncollinear triples onto these rows. There are up to 130 residual rows, so the bitsets are widened to 192 bits. As before, equal or dominated projections can be replaced by maximal projections without increasing the budget. The top-gain upper bound on covered rows and the greedy packing of rows no one option covers together are necessary conditions. Branch on an uncovered row with every maximal covering projection; any viable completion contains an option covering that row. Cache only exhaustive failures at a budget, which also certify failure at smaller budgets. A node cutoff is unknown, never failure.

Actual stdout summary:
```
budget=15 limit=10000 classes=317 labels=1229098 excluded=164 feasible=0 unknown=153 exlabels=634426 flabels=0 ulabels=594672 nodes=2138883 maxrows=130
```

Compiler g++ (Debian 14.2.0-19) 14.2.0. Compile g++ -O3 -march=native -std=c++17 ten-old-screen.cpp -o ten-old-screen, exit 0. Run timeout 85 ./ten-old-screen ten-hereditary.stdout 15 10000 > ten-old-screen.stdout, exit 0. Executed source Git blob bf4f81c1f041fc00dd445d1fc2b4de8b6f0c6194 and SHA-256 97678b97a20833160a9c64d935e95933ce2fff0dc2e0f24abdcf170e01d522e7. Complete actual stdout (318 lines) raw Git blob 0a59927c412c8f8ab688578691437b1fe37d5991, SHA-256 6817f7394b7d307d2e41b0efcae97019e47845f58016195362159698ac213e2e. Lossless archive Git blob 00debe4388f9cb570f794402c0dee0349a15604c and SHA-256 6fe25b8e35b0fcf087aa64e506410a58652f3ce10584f309b2c646d9e3b0e109.

This is a partial native necessary-condition screen, not a proof of the remaining 153 cases. No Lean kernel result or root follows.

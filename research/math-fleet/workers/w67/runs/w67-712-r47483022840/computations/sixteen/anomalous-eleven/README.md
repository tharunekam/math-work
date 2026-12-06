# Arbitrary weights on the minimum-hole strata at orders 273, 274 and 275

At the fifteen-colour 274-edge, 30-hole boundary there are 7,223 labelled direction assignments. Of these, 1,442 have three ordinary complete blank blocks, and 1,060 have blank graph K4 ⊔ K5 ⊔ (K6 minus one edge). The latter are the same single-anomaly geometry as the earlier 273-edge row. The union of the anomalous block and each ordinary block contains at most eleven vertices. The exact finite-order variance improvement with rational constants gives V ≥ (37597/100000)q³ for an acyclic eleven-colour union of mass 2/3+q. This exceeds 3q³/8, so the previous cubic comparison applies. The reverse orders exist for both such unions in 482 cases, yielding the 5/9 bound on arbitrary nonnegative weights. The remaining 578 have the earlier light-anomalous-block bound or the heavy-anomalous-block bound when a heaviest ordinary block has a reverse order with that block.

Together with the complete multipartite theorem this proves 1,924 unrestricted-weight upper bounds among the 274-edge assignments. All 283 minimizing 275-edge assignments are ordinary complete tripartite orientations satisfying the square-free condition on every pair of blocks, and have the same unrestricted-weight upper bound. The previous 72 unrestricted 273-edge assignments are recovered. The other 4,721 assignments at 274 edges have a different blank graph.

For each selected template the verifier compares every coefficient of the true cubic and every coefficient of its pair-count identity. It performs 2,046,800 cubic and 361,200 quadratic comparisons. The certificate file records the ordinary and orientation indices, the vertex blocks, the unique inner arc where present, and each successful reverse order.

Run with the six uncompressed parent and orientation files from the sharp-hole packet:

```sh
python replay.py SHARP_FILES replay-orders.json > replay.json
cmp replay.json receipt.json
```

The order-file SHA-256 is recorded in the receipt. The replacement FiniteSinkVariance and AnomalousBlankBlock modules preserve their ten-colour theorem signatures and add eleven-colour variants. The checker request records their new blob hashes and the existing complete tripartite upper theorem. These Lean sources remain candidates until the corresponding kernel receipt returns.

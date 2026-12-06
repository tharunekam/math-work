# Minimum degree in the exact packing-ratio reduction

At generation 8 the target is a uniform order bound for the exact registered Erdős 159 statement. The earlier balanced-ratio construction has vertices of degree two. This pass asks whether large minimum degree and an exact ratio together suffice to recover a power saving for the original graph.

The proposed construction has three components. First, repeatedly select a vertex of small current degree and delete its closed neighborhood. The selected centers form an independent set, so threshold D costs at most D times the input independence number. Second, replace the low-degree padding pentagons by pentagons with neighborhoods given by evaluations of affine functions over a finite field. Third, adjust the independence number with a bipartite four-cycle-free graph of prescribed part size, built from distinct modular differences. The remaining checks are simultaneous degree and connectivity bounds, the classification of all short cycles, exact independence and packing counts after attachment, and the exponent cost of discarding low-degree vertices.

The original theorem is still open. The previously queued native Lean runs cover only the earlier helper modules.

# Budget 18 nine-defect dual screen through index 141000

Continues 1eb3228b1fc7a46992661e671a547274f9f44046. Eight new intervals of 5000 classes partition [101000,141000). All eight batch exits 0, no LP solver failures. Independent cumulative verifier exit 0. Method unchanged: exact nonnegative integer duals exclude a defect only when W > 18B. Floating point is used solely to propose certificate weights. All unresolved masks retained.

New 11925 certificates representing 66291732 labels. Cumulative 41520 certificates and 229003788 labels excluded; 406345 classes and 2246635924 labels retained. Actual verifier and batch stdout adjacent. Verifier stdout SHA256 9e331f2a4b2f61590afe3e4f3e025d5deb0a8a30f7636828529530119cc5966d. Filtered roster SHA256 4538da1c32d9777a9f8413263fc353c9d709c8a886869e01c67afcaf97c7c4d8. Original roster and executed sources unchanged (hashes in pg-nine-dual18-through61000.md).

Additional exact pruning observation: for any row weights with maximum option load B and total W, an extra of load L in a cover of at most 18 extras forces W <= 17B + L, by summing that extra separately and bounding all others by B. Thus if W <= 18B, writing gap = 18B-W, every selected extra has load >= B-gap. This allows a second independent dual restricted to admissible columns. A 3000-case exploratory pilot on the filtered roster at index 61000 exited 0 and produced zero new exclusions. It is not used to exclude any masks. Pilot source and actual stdout in local archive.

Next unscreened index 141000. Full native raw outputs, source, certificates, exits and roster remain in the local archive. No new kernel result, no full thirteen-defect exclusion, no unrestricted upper bound or explicit limiting density or root.

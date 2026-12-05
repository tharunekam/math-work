# The exact prefix that can be preserved when adding row 4,377

The largest cutoff is **3,872**. There is a witness satisfying every row from 64 through 4,377 that agrees with the archived 4,377-witness at every index from 0 through 3,871. Requiring agreement at index 3,872 as well makes the finite row system infeasible. The displayed extension inserts 3,872 and changes 39 memberships in total. These claims concern one specified donor and one additional row.

For a fixed cutoff C ≥ 2,189, no tested row can contain two terms at least C. The row count is therefore its frozen contribution plus twice a linear expression in the unknown membership bits above the cutoff. Each leaf of the negative certificate specifies nonnegative integer multipliers for lower and upper row inequalities. Subtracting the weighted upper bounds from the lower bounds yields a required value that exceeds the maximum possible value of the resulting linear expression on that leaf. Every branch covers both values of one Boolean variable. At cutoff 3,873 all 2,240 leaves give strict contradictions. The greatest branch depth is 160 and the smallest excess is one.

Run both checks from the directory containing `STATE.json`. The second verifier uses only the Python standard library. It independently recounts the donor and extension and reconstructs the linear expressions using carry-free polynomial products.

```sh
gzip -dc search/relaxations/binary-boundary-4378-3873.json.gz > boundary-3873.json
python search/verify_optimal_cutoff.py search/intermediate/horizon-4377.json search/intermediate/horizon-4378.json boundary-3873.json
python search/verify_frozen_threshold.py search/intermediate/horizon-4377.json search/intermediate/horizon-4378.json boundary-3873.json
```

The uncompressed certificate has SHA-256 `b06da6249cbd6e44bb1ad89b6bfde654b400cbbac4879ec0b0a366c7009f679f`. The [independent receipt](../receipts/optimal-cutoff-3872.json) records the input hashes, full row histograms and split-tree counts.

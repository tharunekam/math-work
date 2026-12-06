# Verified 16,032-curve census archive

The completed census contains 15,902 curves with exactly two positive inputs and 130 with exactly three. Its 15,992 rank-lattice certificates and 40 separately completed exceptional curves cover all 16,032 distinct canonical indices.

The immutable completed source is `ee8210b117167a667cddcc05552c0fa2766f0652`. Artifact `15955687057` came from run `47568239278`. The actual archive was audited by Windows run `47584298994` at source `5ec06c49ec0d92be10a6db95948334e7148561d6`.

The ZIP contains 15439 bytes and has SHA-256 `6814e19e1afab9b64c15246b571b820b91141663789145bd9b92ae8259066289`. The hosted audit checked both JSON members, 328 source-packet digests, coefficient and index coverage, rank dimensions, and square identities. A separate JavaScript decoder checked the same archive bytes, member sizes and CRCs, and the final count partition.

The canonical coefficient-key digest is `9ac410a38b401bd6aeda0ad3cd87a91f0229929582a9f4e88b726abc003aec77`. Every one of the 16,032 sorted keys is distinct.

Index 10589 recovered a full rank certificate in the completed source. This reduces the earlier list of 41 exceptional cases to 40. Index 11522, with coefficients `(699,1028,103787)`, already has a completed rank-four lattice certificate in that source. Its inputs 1 and 8 have square roots 273420 and 6180265. Its available effective-norm fallback was unused in the completed census.

The census processed 9,812,627 initial norm candidates, reached rank nine, and checked 15 supplementary torsion-independence cases. The archive audit verifies source provenance and the completed receipts. The original rank-lattice computations and the separate exceptional-curve proofs provide the all-height arguments.

The archive audit completed before the subsequent execution-service reset. Its immutable hosted run and artifact preserve the original audit evidence.

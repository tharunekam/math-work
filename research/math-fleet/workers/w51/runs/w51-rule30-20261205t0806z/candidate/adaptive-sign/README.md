# Adaptive first-arrival measurement

A site is observed at natural ages zero through eighteen after its own first black cell. Western radii are strictly positive. The eastern family includes the origin. The common nineteen-bit edge models from the October 24 proof by Troy Lowry and OpenAI Codex, R30-20261024-ad6cac, give exactly five western records and 256 eastern records over this window.

For a stored record the supplied decision tree distinguishes all sites in at most five queries. With chronological observations its companion tree uses at most six. The audited trees store each query as an age followed by the white and black branches. The leaf value true means western.

For the western site at radius four, any successful decision-tree path distinguishes that single record from each eastern record on at least one path query. The unique set of at most five ages that does so is 7, 12, 14, 16, 18. Eighteen strictly positive eastern witnesses prove that omitting any one of those ages requires more than five readings. This yields a five-query lower bound for adaptive access to stored records.

An increasing five-query procedure would have to query 7 and then 12 on the western radius-four path. Western radii one and four both answer white at 7. The eastern radius 232 and western radius one agree at age 7 and at every age from 12 through 18. Thus the chronological procedure would classify this opposite-sign pair alike.

The independent JavaScript replay evolves full physical rows at 1,025 signed sites, checks the two concrete decision trees, tests all 16,664 candidate subsets of at most five ages, and verifies the exact finite witnesses. Run `node audit_adaptive_physical.mjs` and compare its output with the supplied certificate. Lean verification of the adaptive bounds is pending. The result concerns finite observations and does not establish eventual nonperiodicity of the center.

The Lean modules and manifest are now in the canonical W51 research source directory. The Python audit in the current run reproduces both decision trees, all eighteen witness rows and the sharp bounds from complete physical rows.

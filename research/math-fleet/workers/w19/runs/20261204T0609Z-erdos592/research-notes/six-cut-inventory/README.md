# Six-cut countergraph audit

The current source and persisted Lean 4.33.1 receipts verify the finite obstruction used by W19SixCutCountergraph.failure_iff. Independent enumeration matched every ordered pair of encoded physical records to its position and certificate identifier in the actual source tables.

| Left cuts | Right cuts | Left tables | Right tables | Distinct physical keys |
|---:|---:|---:|---:|---:|
| 1 | 0 | 1 | 1 | 1 |
| 2 | 1 | 3 | 1 | 3 |
| 3 | 2 | 9 | 3 | 27 |
| 4 | 3 | 27 | 9 | 243 |
| 5 | 4 | 81 | 27 | 2187 |

The public combined table contains 2,460 explicit event-word certificates. The remaining case is the physical table pair ([[1]], []), encoded ([1,0,0], [0]). W19ActualCutBalance.insideZero identifies it and W19InsideCover.zeroPair_solved handles it separately. Thus 274 earlier cases consist of 273 table entries and the zero-right case. Adding the 2,187 five/four entries gives 2,461 distinct pairs.

Each of the nine five/four batches includes nine left tables and every one of the 27 right tables. The source and audit hashes were checked against all native receipts for these batches and their nine corresponding row-lookup modules. Every source compile exited zero with empty compiler output. Each Batch.checked and Batch.size axiom print reported only propext.

| Batch | Zero-based global keys | Native certificate compile receipt SHA-256 |
|---:|---:|---|
| 0 | 0–242 | `e5ebb21a191f7bb0279ec0b4922cd1011b39956669897044232ce50c2de83e45` |
| 1 | 243–485 | `714e97afce0304ff5048c9ec34e5deca93294b533913fcde17820028f48f69b8` |
| 2 | 486–728 | `4ad60051dbdcdc19786648dbf547512adc75349a8ec4bf3237d579077ed7fd42` |
| 3 | 729–971 | `b5c5ca7648066af5304d7f2f778cd36bf8f9c6089853a07d83863c73491883bc` |
| 4 | 972–1214 | `5c8bb75cd8e8f2b6ea31f10ada6f63ff6b124c1937bcfd36e648ff5505280e75` |
| 5 | 1215–1457 | `55c312c12b48520f29718043df1935764cac1750d1b9007429db58afd59ac651` |
| 6 | 1458–1700 | `85fb4e855f139de9da357976581343be7151c4fd2d0debbd0f626ad7bcc3284d` |
| 7 | 1701–1943 | `c0727b3e1ed669be00fdfcce6ac55c44fe56d7856733e482a9ef41c0a9cbe40d` |
| 8 | 1944–2186 | `b84d866ddb0fc28ba54b3d11e960bf85a18d3aa66ac1cfb423a9d02ace8e7eab` |

The iff characterizes failure at ω^(ω³) with a triangle-free graph having no independent set of full order type. A single order embedding serves every infinite numerical reservoir H and every floor. For each such choice the theorem supplies a strictly increasing winning sequence with range in H, and a genuine inside edge trace with at least six left and five right cuts. The trace type records increasing physical Builder values above the floor. Membership of each concrete trace value in H is absent from its stated conclusion. The reverse implication uses the graph and absence of a full independent set. The equivalence leaves existence of such a graph open.

The complete index is in physical-keys.tsv.gz. Its uncompressed SHA-256 is 0dd84f18f7fa15e4b9d2c4b89b756b1c232b45fcd305b747eb4d0af9d3106367. report.json binds source, receipts and pins. Run python3 -I research592/source-scout/six-cut-inventory/verify.py from the workspace root to reproduce the audit. The audit reused the recorded native compiler runs. It made no changes to the Lean modules.

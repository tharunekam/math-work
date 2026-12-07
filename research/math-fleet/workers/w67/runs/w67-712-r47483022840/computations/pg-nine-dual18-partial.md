# Budget 18: partial nine-defect exact integer dual screen

Input is the 447865-class, 2475639712-label conservative roster from d1ba5add2e863cc99d7bf711b71a0b6e9949bf95 (raw SHA256 501a571a02596c2b5e0c019279c59453bf56e5bac4242a49f2af9dd8a5e57b64). This concerns the disjoint fourteen-point five-cover PG-defect problem, not the foreground signed equality calculations.

For each missing set D, take the old five-rows containing no retained PG triple. If at most 18 noncollinear old triples cover those rows, nonnegative integer weights on the rows have total W at most 18B, where B is the maximum sum of weights incident to any noncollinear triple. This follows by summing the loads of a proposed cover; each row weight is counted at least once. Hence W > 18B is an exact exclusion. The LP only proposes weights. The independent verifier reconstructs the geometry, verifies seed and orbit identities, decodes every recorded weight, and computes loads with unbounded Python integers. Unverified cases stay in the roster. No geometric kernel registration is asserted.

Sorted input order: descending row count, increasing seed. Eight complete half-open intervals [0,1000), [1000,6000), [6000,11000), [11000,16000), [16000,21000), [21000,31000), [437865,442865), [442865,447865) exited zero and reported no solver failures. The [427865,437865) invocation was interrupted by an outer timeout, with no captured child exit; its 3590 complete newline-terminated JSONL records were all independently verified. No verdict on unrecorded cases. The independent verifier exited zero; adjacent stdout is exact.

11927 exclusions, representing 64883208 labelled masks. Remaining 435938 representatives, 2410756504 labels. This is a conservative partial screen, not complete nine-defect classification at budget 18. Continue the middle slices and any uncertified portion of the interrupted slice or use stronger exact cap bounds before hereditary extension.

Executed source Git blobs and SHA256:
- nine-dual18.py dab19f7173f748da6b771cc456b163ec52e0ad63 / e5959542aa31c00e677312645c24b8d415ccd521d8b7e0964292e3363c4b116c.
- verify-nine-dual18.py 2931dc08776664d8e84e8ec9fc3dcce9fe0ae162 / 78952b4b4c03ae2de2c39e8c3285baadaf282e6e381c98f1f9ec2928d7841e33.
- pg-nine-dual18-partial-verify.stdout f7dbc327444e17d3739955910d3a7ddddcb6a36c / c8019c52687aa80c84d7e13fe8395df3647702b8f157133a328f9b53d130d344.
- nine18-filtered.stdout SHA256 1c91eb6538ce7d845705aaa4b4d8db5536bf06506b230200eae542819c6387e4.

Complete native streams, certificates, actual exits, interrupted invocation record, raw input and filtered output are in local w67-budget18-nine-dual-partial-receipts.tar.gz SHA256 cbfc7d04c4f5b0e7341ec9f832befc3eb71cd249405c04ff48cf13d335aa213c; all 44 internal manifest entries matched after extraction. Large streams remain local. Six pinned Lean checker jobs (47718771072, 47725174796, 47725612544, 47739023841, 47745363005, 47752876656) remain queued at inspection. No new kernel verdict, unrestricted extremal bound, explicit limiting density or root solution.

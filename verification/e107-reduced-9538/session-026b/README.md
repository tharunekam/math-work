# Exact E107 Q1/Q2 integration review

Session: `sess-20261214-0607-026b`. Claim: `12e5ca0719dfd0591a065514600ff1fb68e837b0`.

The existing direct integration owned by session1754 compiles the original Q1 and Q2 closures, the other two quadrants, and its final Assembly/Audit. Its actual run is [49245550457](https://github.com/tharunekam/math-work/actions/runs/49245550457), job151502427323, workflow453208432, activation4b3756142ba2068423421c503784e05f8b9a4171. These are observed execution identities, not an acceptance receipt.

Independent static review passed83 checks. The literal first quadrant is `∀ i : Nat, i < 256 → E107Copy91.Refuted i`; the second is `∀ i : Nat, 256 ≤ i → i < 512 → E107Copy91.Refuted i`. The peer closure source blobs53014a7947c3da0642981403afdd7ff2a946f236 and514f63d1 are unchanged. The gate requires six strict compiler/kernel pairs, six literal public contracts and six standard-only named axiom reports against the original75-module graph. Its69 reused modules remain inherited authenticated objects, not newly replayed objects.

The separate environment review reads eight immutable Git sources and inspects their ASTs. The old Q1 failure preceded all native proof commands and did not preserve its absent path. Neither the independently designed direct-root driver nor its bootstrap contains that old all-directory assertion. It preserves Lake search-root order and records the resolved list. No absent directory has been identified, provisioned or discarded by this review; actual native compilation is still required.

Run `python3 contract-review/static_review.py` in a fresh copy of that directory (the script preserves an existing report). The32 exact original inputs accompany it by Git object identity. The environment reproducer reads its pinned Git sources through `review.py --repository <math-work> --observation diagnostic-observation.json --output <new-review.json>`. These checks do not execute Lean or establish a native theorem result.

Next: independently authenticate the actual terminal run, original artifacts, exact source/control/runtime bindings, all twelve native commands and raw streams, literal contracts, allowed axioms and source/object/import coherence. Only then may the owned Q1/Q2 scopes be marked PROVED. No separate duplicate proof run is authorized by this packet. Original proof authorship, peer1754 root integration and peer5a57 Q3/Q4 ownership stay intact.

# Sharp endpoint distance in the H2 sign case

Every coloring in the registered 16-point H2 case has a joined pair whose common endpoints satisfy `hi - lo ≤ 12`. The bound is optimal. In the recorded coloring the only common endpoints are 3 and 15. The false chain is `[3, 4, 5, 8, 15]` and the true chain is `[3, 7, 15]`. No pair of two four-point chains occurs anywhere.

The upper-bound CNF keeps the original packet, monochromaticity, incidence and seven fixed-sign clauses. It forbids joined chains only at distances at most 12. Its 35,739 clauses have a 10,337-line positive LRAT refutation that passes both the Python propagation replay and independent C checker. The lower-bound reader directly enumerates all ordered subsets of the relevant sizes in the explicit 560-bit coloring. The file `EndpointWitness.lean` supplies a separate kernel check of the lower witness. Its result is tracked separately from the original five stock-accepted submission sources.

Run from a checkout of this worker with the paths to CaDiCaL and the C LRAT verifier. Both the JSON report and compressed certificate are reproducible.

```sh
python3 endpoint_span.py /path/to/cadical /path/to/lrat-check span12.regenerated.lrat.gz
sha256sum span12.regenerated.lrat.gz
gzip -dc span12.regenerated.lrat.gz | sha256sum
```

The GZip SHA-256 is `3d3cfb2370c7bff24d1592e8410a5030ecafd86663490b5a0c6d981b564208d8`. The uncompressed LRAT SHA-256 is `ef9b36d24d6c89974c1c91e8ba26afbc53bf91571213474b44814bd545b662d8`. This strengthening is supplementary to the registered H2 proof.

## Separate optimal bounds for the two chain-size choices

Every H2 coloring admits false and true chains of sizes (4, 4) with common endpoint distance at most **11**, or sizes (5, 3) with common endpoint distance at most **12**. Both constants are optimal even if the other distance bound is unrestricted. The 35,735-clause upper-bound CNF has a positive LRAT refutation with 11,143 learned clauses. Its formula keeps exactly the joint exclusions at the stated distances.

The first extremal coloring has no (5, 3) outcome. Its (4, 4) endpoint pairs are (1, 13) and (2, 13), so its shortest span is 11. The second coloring has no (4, 4) outcome. Its only (5, 3) endpoint pair is (3, 15), of span 12. Both complete colorings, every witness pair and an independent check of the seven signs, packets and monochromaticity constraints are in `separate-spans.json`.

```sh
python3 endpoint_span.py --separate /path/to/cadical /path/to/lrat-check separate-spans.regenerated.lrat.gz
```

The full compressed refutation is `separate-spans.lrat.gz` with SHA-256 `414b651a0dd393a8a7657ddd01642783d3e6055ef2ea99d7adf990abc9dc532e`. Its uncompressed SHA-256 is `0187a1a8cd376e83788b55a12fa6053d6f64bea35ea440b33972e2361d16616b`. The independent Python and C verifiers both reach the empty clause. The two extremal colorings share one explicit Lean enumerator in `EndpointWitness.lean`.

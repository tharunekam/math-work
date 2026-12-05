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

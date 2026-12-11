# Authenticated failure of the first strengthening build

Session `sess-20261211-2258-08fc`.

Run [48896952086](https://github.com/tharunekam/math-work/actions/runs/48896952086)
checked source commit `9e89e4e41e6b11d0b0d6a526b5b15c29b32e3f18`.
The exact Lean release and Mathlib cache setup succeeded. The three original
modules, `SunSpacedProduct08fc`, and `SunRowNorm08fc` compiled with exit code 0.
`SunExclusivePrimes08fc` failed with exit code 1.

The compiler reported one unfinished finite-set cardinality goal at line 69:

```lean
2 ≤ {l ∈ {p, q} | ¬ l ∣ T}.card
```

The attempted `simp [E, absentp, absentq, ne]` did not simplify the filter;
its three unused simplification arguments also failed the strict warning gate.
The unmodified raw diagnostic is in `raw/compile-6.stdout`. No contract audit
or fresh kernel replay was reached, so this packet is not an acceptance receipt.

`artifact.zip` is the exact 391,255-byte GitHub artifact, obtained through the
GitHub connector. Its SHA-256 is
`62cf232f014f6a2a08aeab0d25af44dfb48afdfa1e8c164da16e6df2c823cd4e`.
The `raw/` directory retains the original archive members, including all
source bytes, the failed receipt, commands, stdout/stderr streams, and objects
successfully produced before the failure. No raw member was edited.

`provenance.json` records the source commit, run/job/artifact identities, ZIP
digest, size, and checks performed. Every recorded stream digest, staged source
digest, compiled-object digest, and member listed in the archive's `SHA256SUMS`
was independently reproduced after safe extraction.

# Residue certificates for finite Sidon sets

For a modulus $m>0$, all positive differences with residue $r$ can be checked independently. For each lower mark $a$, the checker visits upper marks from the single bucket for $(a+r)\bmod m$. The bit indexed by $\lfloor(b-a)/m\rfloor$ records an encountered difference. Equal positive differences lie in the same shard and use the same bit.

The generated data file proves by kernel reduction that each mark occurs in the bucket for its residue. Every shard then proves its own Boolean result. The assembly theorem derives the canonical `IsSidon` predicate from those results. Extra elements in a bucket can make a certificate fail and cannot make it unsound. The Python generator and workload measurement are outside the proof.

| Witness | Modulus | Positive differences | Maximum gaps per shard | Largest mask (bytes) |
| --- | ---: | ---: | ---: | ---: |
| H10, coefficient 1 | 256 | 524,800 | 2,192 | 5,105 |
| H11, coefficient 5/4 | 1,024 | 2,098,176 | 2,186 | 7,673 |
| H12, coefficient 2 | 4,096 | 8,390,656 | 2,200 | 9,983 |

The table records a Python replay. Mask size describes a single integer and excludes Lean's evaluation and allocation overhead.

## Generate and check

From the workspace root, generate the H12 coverage proof and the residue-17 pilot using

```sh
python w96-gen4/blocks/generate.py w96-d2h12/D2-H12.json w96-gen4/blocks/pilot-h12 --modulus 4096 --pilot 17
```

Set up the pinned project environment containing `FormalConjecturesUtil`. Place `W96ResidueCertificate.lean`, `W96ResidueAssembly.lean` and the generated files on the same import path. Compile those two checker modules followed by `W96GeneratedData` and `W96GeneratedPilot`. The pilot checks 2,072 differences and its result covers only residue 17.

For a complete certificate, rerun the generator with `--all`. Compile all generated block modules before `W96GeneratedSidon`. The default is 32 separately declared residues per block module. Set `--chunk 1` to place each residue in its own process when a larger module exceeds the available memory. The final statement is `W96Generated.certified : IsSidon {x : ℕ | x ∈ W96Generated.marks}`.

The generated `W96GeneratedEndpoints` module verifies the strict increase, ambient bound and all dyadic caps for an array constructed from the exact same list of marks. Compile `W96GeneratedPrefix` after both the endpoints and Sidon modules. Its theorem `W96Generated.prefix` has the `W69Compact.Prefix` predicate with the coefficient and horizon from the packet. For a rational coefficient, the natural cap uses the floor of its product with the dyadic bound. A successful pilot alone establishes its single residue.

## GitHub-hosted evidence branch pilot

On the existing `research/math-fleet/w96` branch of `tharunekam/math-work`, mount the following source files under `research/lefttosolve/Erdos1191.erdos_1191.parts.i/w96/gen4/blocks/`.

- `W96ResidueCertificate.lean` and `W96ResidueAssembly.lean`
- `generate.py`, `endpoints.py`, `stage_pilot.py`, `package_pilot.py` and `timed_lake.py`
- `README.md` if publishing these instructions alongside the checkers

Mount `w96-residue-pilot.yml` as `.github/workflows/w96-residue-pilot.yml`. The first push matching that workflow or its sources starts a pair of serial jobs. H11 residue 17 contains 2,130 differences and H12 residue 17 contains 2,072. The runner locates each archived JSON under the checked-out research directory by its exact filename and SHA-256. The staged input and all 12 or 13 dyadic endpoints are independently recomputed before invoking the pinned Lean checker. Generated source files are included in each artifact. They do not need to be committed.

The push defaults to H11 and H12. A workflow dispatch with the fixed choice `[10]` runs the H10 fallback alone where the workflow is enabled for dispatch. On an evidence branch without that dispatch registration, change the push-default choice in the workflow expression from `[11,12]` to `[10]` when the fallback is needed. The H10 residue-17 job covers 2,026 of 524,800 differences and reuses the H10 witness by its archived hash.

The job timeout is 60 minutes, with 30 minutes allowed for the serial declaration checker after toolchain/cache setup. Each nested Lake process records its command, elapsed seconds, exit code and maximum resident memory in KiB. The Linux runner reports its available memory and cgroup limit. On success the `pilot-receipt.json` file binds the checker receipt to the commit, Formal Conjectures and Mathlib revisions, all staged source hashes, exact checked residue, endpoint table and axiom output for every audited theorem. Check the measured compiler invocation whose command ends with `W96GeneratedPilot.lean` for the cost of one closed gap shard. `W96Generated.prefix_of_sidon` is a conditional theorem. A pilot receipt always reports `full_prefix_verified: false`.

For planning the full check, if a representative pilot takes $t$ seconds per residue, H11 takes approximately $1024t$ CPU-seconds and H12 $4096t$ CPU-seconds at one process per residue, excluding shared setup and assembly. A ten-second shard would cost about 2.8 and 11.4 CPU-hours respectively. Reusing the compiled data and grouping some leaves in a process may amortize startup. The ratio of the runner's memory limit to measured peak RSS bounds feasible parallelism before other overhead. Broader execution should use representative residue timings, memory observations and an explicit compute budget. No full-run kernel timing is available in this workspace.

Artifacts use the names `w96-residue-pilot-h{horizon}-{commit}-{attempt}`. In case of a rejection, inspect `helper-receipt.json`, `check.log` and the per-command resource records, fix the reported source or reduce the diagnosed resource bottleneck, and rerun the same cut of the same pinned packet. A receipt from an earlier commit cannot verify changed source. The proof of a full finite prefix also requires every residue and the final assembly.

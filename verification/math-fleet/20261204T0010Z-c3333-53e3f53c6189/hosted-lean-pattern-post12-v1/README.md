# Independent Pattern proof slices

The request requires seven modules to compile and all 73 named declarations to pass the allowed-axiom audit. The three dependencies previously passed all 68 reports in hosted run 47296906916. Four new modules each import the same accepted `PatternPrefixLReview` source. This gives each slice its own compiler process and resource measurements.

| New diagnostic module | Declarations | Cap |
|---|---|---:|
| PatternBoundsSliceReview | `pattern_bounds`, `pattern_inside` | 180 seconds |
| PatternTransposeSliceReview | `pattern_transpose` | 180 seconds |
| PatternNoFixedSliceReview | `pattern_no_fixed` | 180 seconds |
| PatternFlagsSliceReview | `representativeFlags_eq` | 180 seconds |

Full bridge V8 run 47299524934 recorded 165 of 191 reports. Its Pattern process exited with signal 9 after 105.343 seconds, and the cgroup recorded an OOM kill. The authenticated 4,096-byte output fragment preserves eleven complete markers and a truncated twelfth at line 975. It bounds the investigation without identifying which subsequent declaration or operation caused the kill.

Each diagnostic copies its proof body and any required literal definitions from the exact original Pattern source. The construction record binds byte offsets and hashes. Geometry, PhysicalSymmetry and L8 retain their exact previously checked bytes. The frozen request, audit source, prior raw receipts, integrity reports, progress fragment and source review are included. The five renamed diagnostic reports add zero declarations to the original Pattern proof. That module still requires 26 original reports, and the complete bridge request still requires 191.

The runtime retains the L8 scheduler, compiler settings, three allowed axioms and fail-closed receipt finalizer. Geometry has 480 seconds, PhysicalSymmetry 300, L8 and each slice 180. The shared source deadline is 1,320 seconds with another 180 seconds reserved for the audit. The offline container uses two CPUs and a 6 GiB limit. The workflow uses the owned Pattern prefix concurrency group and triggers on 13 exact paths.

Run the following from the workspace root to check this packet against the source and runtime manifests. The command performs static checks only.

```sh
python3 -B hosted-lean-pattern-post12-v1/review/static_check.py --check-manifest
```

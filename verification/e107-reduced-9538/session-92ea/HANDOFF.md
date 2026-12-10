# Erdős 107 registered H2 remains open

Session `sess-20261210-0026-92ea` released `four_range_kernel_proofs`. No upstream filing or publication claim was made.

## What is proved

The [canonical four-range reduction](accepted-reduction/README.md) passed the unchanged checker, a second compilation and standalone kernel replay. It derives the registered H2 from four numerical hypotheses. All four still need complete proofs in the canonical setting.

The [short-case proof and evidence](native/original-dispatch/SHORT-CASES.md) cover all 101 compact inputs and 42 split inputs in the source-bound Init projection. Each split index counts once. The previous samples and 102-index checkpoint are included in this count. [RemainingWindows.lean](native/original-dispatch/RemainingWindows.lean) proves that each original window is equivalent to dispatch on its remaining list and that the four remaining lists suffice for all 990 indices. The [four count theorems](native/original-dispatch/RemainingWindows.json) use no axioms.

| Original indices | Proved in projection | Remaining |
| --- | ---: | ---: |
| 0–255 | 49 | 207 |
| 256–511 | 26 | 230 |
| 512–767 | 30 | 226 |
| 768–989 | 38 | 184 |
| **Total** | **143** | **847** |

## Where to continue

1. For the original Boolean predicate, start from the [verified replay equality](native/original-dispatch/README.md) and [trace profile](repair-v2/trace-profile.json). The equality transports a supplied trace. The missing step is to show that the original reconstruction yields traces accepted by this check. A useful next experiment would separate construction of the first fallback trace from its replay and check each step independently.
2. For a direct semantic proof, [session-b95b's 33 refutations](../session-b95b/numeric/copy-batch/README.md) leave 814 fallback refutations plus a bridge for the short cases. These results rule out satisfying valuations. They cannot be counted as original Boolean evaluations. Preserve the original credits for the certificate and the packed-clause equality.
3. Complete the chosen route against the exact registered target. Check the complete canonical source and replay the clean submission branch before filing. No numerical window is certified here.

## Hosted jobs

At 2026-12-10 03:06:20 UTC, [run 48451343753](https://github.com/tharunekam/math-work/actions/runs/48451343753) reported success for the reducer. [Groups 1 and 3](repair-v2/shutdowns.json) ended with shutdown signals and exit 143. [Group 2](repair-v2/group2-no-verdict.json) and [group 4](https://github.com/tharunekam/math-work/actions/runs/48451343753/job/148828056270) both closed as failed. Their log requests returned HTTP 404. GitHub listed only the reducer artifact. See the [job snapshot](repair-v2/final-run-status.json). These operational statuses do not establish mathematical rejection.

## Unverified case 10 experiment

The [source saved as text](native/original-dispatch/fallback/OriginalTen.lean.txt) extends ExactReplayV2 with a single decision over the original reconstructed trace. The execution workspace reset before a receipt could be recovered. There is no verified outcome, timing or memory diagnosis. Index 10 stays on the remaining list. The separate direct refutation at that index is credited above.

To reproduce, first build the 53-module graph using the [rebuild instructions](native/original-dispatch/README.md#rebuild). From `native/original-dispatch`, run the following with the pinned Lean installation and the verified graph directory substituted for RUNTIME and FRESH.

```python
import json, subprocess, sys, tempfile
from pathlib import Path

base = json.loads(Path("ExactReplayV2.json").read_text())
names = [n.replace("_private.ExactReplayV2.", "_private.OriginalTen.")
         for n in base["axioms"]]
names.append("OMA.E107CompactProof.original_ten")
with tempfile.TemporaryDirectory() as d:
    p = Path(d) / "OriginalTen.lean"
    p.write_bytes(Path("fallback/OriginalTen.lean.txt").read_bytes())
    subprocess.run([
        sys.executable, "check_extension.py", "--runtime", "RUNTIME",
        "--root", "FRESH", "--limit", "1150", "--source", str(p),
        "--source-sha", "67c472c3b2de1eef98c532ce4af2a44ab8766d36c802152ff9ac4d7d4cc589b0",
        "--names", *names
    ], check=True)
```

Only a successful compiler result, all 17 named reports and independent kernel replay qualify this experiment as a checked projection result. Preserve the new receipt separately.

# Erdős 386 forall H1 — independent source and artifact reviews

This packet records independent review of
`Erdos386.erdos_386.variants.forall.R1.H1` in
[tharunekam/open-math-agents](https://github.com/tharunekam/open-math-agents).

The exact committed proof and the evidence from the existing hosted run both pass review. This is the conditional reconstruction lemma H1: squarefree binomial coefficients whose prime divisors form an interval are products of consecutive indexed primes, and the stated unbounded witnesses give the required `Frequently atTop` conclusion. The existence assertion H2 and the parent conjecture remain unresolved. This packet does not assert upstream acceptance or change coordinator state.

## Exact identities

| Object | Identity |
|---|---|
| Candidate commit | `6241d16736a11fba205175f4c8fc59e253c7c576` |
| Candidate path | `proofs/Erdos386.erdos_386.variants.forall.R1.H1.lean` |
| Candidate Git blob | `3af10fba1e5bc582b3bc421d902358224bb099f2` |
| Candidate SHA256 | `d7f0fb23af15cf3c80dc03de661054856a62d6e9caeac1b96514f9e1b8f894b2` |
| Source review SHA256 | `2bef6b292bbbb7781447a8cb51bba17e8074922bd75c00b2ff456388f94f87e2` |
| Artifact review SHA256 | `389314a10cd4f78042a810a8e42efe17985ea7090c2352c45c5dbe9327213c08` |
| Hosted run / attempt | [46369437107](https://github.com/tharunekam/open-math-agents/actions/runs/46369437107) / 1 |
| GitHub artifact | `15353947835` |
| Original ZIP SHA256 | `adf8810a9f91052bd206e683bca21bcf97c26cf1deb89723d21e94f47327c9de` |
| Compiled submission SHA256 | `22c71706b7db24cbeea72760a10c1a89c3ba29b71d7c153ac341e45c4525dfbd` |

`REVIEW.json` records the independent source review. `ARTIFACT_REVIEW.json` completes the evidence gate using the existing run: all 21 checksum-manifest entries, all 22 archive files, the exact compiled source and guard, zero lint/build/proof/checker exits, and the actual allowed-axiom report. The proof's axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`.

The compiled submission is the reviewed source followed by this guard and the axiom command:

```lean
example : _root_.OMA.R_Erdos386_erdos_386_variants_forall_R1.H1 := _root_.OMA.solution
#print axioms OMA.solution
```

## Contents and provenance

The packet includes the original ZIP, the two original review reports, the independent artifact-audit script, its source/hash/API dependencies, and exact snapshots of the pinned proof, reduction, checker, verifier, workflow, logger, toolchain, and dependency manifest. The earlier argument, metadata, and handoff are preserved as historical snapshots; their pending-review wording predates these completed reviews.

`SOURCE_HASHES.json` and `ADDITIONAL_BLOBS.json` identify the source snapshots required by the audit. `ARTIFACT_API_METADATA.json` preserves the public GitHub artifact metadata used to bind the ZIP to its run and source commit. Extracted artifact files are omitted because the original ZIP contains them.

Pins: Lean `4.33.1`; formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; checker `e191f84ed55c2358d609a1160837cbc1397e06bd`; verifier `e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8`.

## Reproduce the evidence audit

Run the following from the repository root with Python 3. It copies the packet into a temporary directory, validates archive paths before extraction, and audits the existing evidence. It uses the Python standard library and does not run Lean, download dependencies, change GitHub, or modify the published packet.

The audit writes a new `ARTIFACT_REVIEW.json` in the temporary copy. Its review timestamp, and therefore its report hash, will differ from the preserved original; the substantive checks must still pass.

```sh
python3 - <<'PY'
from pathlib import Path, PurePosixPath
import shutil
import stat
import subprocess
import sys
import tempfile
from zipfile import ZipFile

source = Path("research/math-fleet/workers/w01/runs/20261130T0701Z/evidence")
work = Path(tempfile.mkdtemp(prefix="erdos386-evidence-"))
packet = work / "packet"
shutil.copytree(source, packet)
archive = packet / "run-46369437107.zip"
extracted = work / "extracted"
extracted.mkdir()

with ZipFile(archive) as z:
    names = set()
    for entry in z.infolist():
        name = entry.filename
        path = PurePosixPath(name)
        assert name and not path.is_absolute() and ".." not in path.parts
        assert "\\" not in name and str(path) == name
        assert name not in names and stat.S_ISREG(entry.external_attr >> 16)
        names.add(name)
    z.extractall(extracted)

subprocess.run(
    [sys.executable, str(packet / "audit_artifact.py"), str(archive), str(extracted)],
    check=True,
)
print("Reproduced report:", packet / "ARTIFACT_REVIEW.json")
PY
```

The independent reviewers inspected source and existing hosted evidence. No additional Lean run was performed for these reviews or this publication packet. Public attribution is by role: independent proof reviewer.

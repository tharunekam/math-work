"""Materialize one archived Init core and an explicit original-soundness transport."""
import argparse
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ORIGINAL = "research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate/development/ZeroThree.lean"
CUT_BRIDGE = "research/math-fleet/workers/w406/zero/frontier/reflection/VerifiedCut.lean"
ORIGINAL_BLOB = "82d732ecd5aeb21662f95f356ddbd4768f6779de"
CUT_BLOB = "dce21bc37d58a6a4516bced8ac35379cc618b2fe"
CORE_SHA256 = "59d41ff9bf19b873f8a0998ab4606da8292f94d90d104f2082ebb777a0e5887a"


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def source(repo, path, blob):
    data = (repo / path).read_bytes()
    if git_blob(data) != blob:
        raise ValueError("Unexpected immutable source " + path)
    return data.decode()


def materialize(repo, output, pilot, archived_core=None):
    original = source(repo, ORIGINAL, ORIGINAL_BLOB)
    cut = source(repo, CUT_BRIDGE, CUT_BLOB)
    section = original[original.index("private def primList"):
                       original.index("private lemma prim_eq")]
    section = re.sub(r"\blemma\b", "theorem", section)
    core = ('import Init\n\nlocal notation "ℕ" => Nat\n\n'
            'namespace MathFleet.W114.ZeroThree\n\n' + section + "\n" + cut)
    if sha256(core.encode()) != CORE_SHA256:
        raise ValueError("The generated Init core differs from the reflection source pin")
    if archived_core is not None and archived_core.read_bytes() != core.encode():
        raise ValueError("The native archive has a different Init core")
    if pilot:
        section = original[original.index("private def primList"):original.index("inductive Cert")]
        full = ('import Init\n\nlocal notation "ℕ" => Nat\n'
                'namespace MathFleet.W114.OriginalZeroThree\n' + section +
                '\nabbrev nodeTest := checkNode\nabbrev successorList := genChildren\n'
                'end MathFleet.W114.OriginalZeroThree\n')
    else:
        if original.count("MathFleet.W114.ZeroThree") != 2:
            raise ValueError("Unexpected original namespace boundary count")
        full = original.replace("MathFleet.W114.ZeroThree", "MathFleet.W114.OriginalZeroThree")

    modules = {
        "MathFleet/W114/ZeroThree.lean": core,
        "MathFleet/W114/OriginalZeroThree.lean": full,
        "MathFleet/W406/ZeroTransportCore.lean": (HERE / "ZeroTransportCore.lean").read_text(),
    }
    if pilot:
        modules["MathFleet/W406/ZeroTransportAudit.lean"] = (
            "import MathFleet.W406.ZeroTransportCore\n"
            "#print axioms MathFleet.W406.ZeroTransport.nodeTest_agrees\n"
            "#print axioms MathFleet.W406.ZeroTransport.successors_agree\n"
            "#print axioms MathFleet.W406.ZeroTransport.valid_to_original\n")
    else:
        modules["MathFleet/W406/ZeroTransport.lean"] = (HERE / "ZeroTransport.lean").read_text()
    inventory = []
    for path, text in modules.items():
        destination = output / path
        destination.parent.mkdir(parents=True, exist_ok=True)
        data = text.encode()
        if destination.exists() and destination.read_bytes() != data:
            raise ValueError("The output contains a different source for " + path)
        destination.write_bytes(data)
        inventory.append({"path": path, "sha256": sha256(data), "git_blob": git_blob(data),
                          "bytes": len(data)})
    manifest = {
        "status": "SOURCE_PREPARED_NATIVE_CHECK_PENDING",
        "pilot": pilot,
        "original_zero_blob": ORIGINAL_BLOB,
        "verified_cut_blob": CUT_BLOB,
        "archived_core_checked": str(archived_core) if archived_core else None,
        "sources": inventory,
        "compile_order": [row["path"] for row in inventory],
        "source_only": True,
    }
    (output / "zero-transport-source-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    return manifest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--pilot", action="store_true")
    parser.add_argument("--archived-core", type=Path)
    args = parser.parse_args()
    print(json.dumps(materialize(args.repository, args.output, args.pilot, args.archived_core), indent=2))

#!/usr/bin/env python3
"""Prepare or check the eight scoped Group716 sources without running Lean."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess


SESSION = "sess-20261214-0409-8f15"
CLAIM = "d7c0ca121346d285a4d892963dd362fc7a4dc702"
ORIGINAL = "b6e1c930043bbd5dbd883a7db46735e5ce6b2135"
MANIFEST = "verification/e107-reduced-9538/session-n2xr/canonical-packet/source-freeze/source-manifest.json"
DEST = "lemmas/E107Session8f15/PacketGroups/Group716"
EVIDENCE = "verification/e107-reduced-9538/session-8f15/group716"
QUADRANT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H3_R2"
REDUCER = QUADRANT + "_H3_R1"
EXPECTED = {
    "reduction11": "20fa483b113fc927573ec6a7128dd8d79562d9257b7fca8662dc5e1344734df1",
    "leaf27": "17a5be76ac0d4691df3c734284fbe19ea6b138ed5d0054f7cb22c91e315edb0c",
    "leaf28": "60be2435946c9ce768caf8546f8dcb9d35abba06566426e4ba50b5a4b19f9e69",
    "leaf29": "2087711f234cd637cfb9f53770d1c22fceb4f0f75a337fbdb1356b039429bf78",
}
OLD_HEADER = b"\n/-\nCanonical certificate packaging"
NEW_HEADER = b"\n/-!\nCanonical certificate packaging"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Check existing outputs without writing.")
    args = parser.parse_args()
    repo = Path(subprocess.check_output(
        ["git", "-C", str(Path(__file__).parent), "rev-parse", "--show-toplevel"], text=True
    ).strip())

    def read(rev, path):
        return subprocess.check_output(["git", "-C", str(repo), "show", rev + ":" + path])

    source_manifest = json.loads(read(ORIGINAL, MANIFEST))
    originals = {row["id"]: row for row in source_manifest["files"] if row.get("id") in EXPECTED}
    assert set(originals) == set(EXPECTED)
    outputs = {}
    records = []

    def record(path, data, **metadata):
        assert path not in outputs
        outputs[path] = data
        records.append({"path": path, "bytes": len(data), "sha256": sha(data),
                        "git_blob": git_blob(data), **metadata})

    for original_id in ("reduction11", "leaf27", "leaf28", "leaf29"):
        row = originals[original_id]
        raw = read(ORIGINAL, row["source_path"])
        assert sha(raw) == row["sha256"] == EXPECTED[original_id]
        assert len(raw) == row["bytes"]
        assert git_blob(raw) == row["git_blob"]
        assert raw.count(OLD_HEADER) == 1 and NEW_HEADER not in raw
        stock = raw.replace(OLD_HEADER, NEW_HEADER, 1)
        assert len(stock) == len(raw) + 1
        assert stock.replace(NEW_HEADER, OLD_HEADER, 1) == raw
        name = "Intermediate" if original_id == "reduction11" else "Leaf" + original_id[4:]
        module = ("OMAReductions." + REDUCER[4:] if original_id == "reduction11"
                  else "E107Group716Original" + name + "_8f15")
        common = {
            "original_id": original_id,
            "original_commit": ORIGINAL,
            "original_source_path": row["source_path"],
            "original_bytes": len(raw),
            "original_sha256": sha(raw),
            "original_git_blob": git_blob(raw),
            "range": row["range"],
            "imports": row["imports"],
        }
        record(DEST + "/" + name + ".lean", stock,
               kind="stock", module=module, theorem=row["theorem"],
               transformation="Insert one ! in the opening module comment; no other change.",
               original_restored_exactly=True, **common)

        if original_id != "reduction11":
            namespace = "E107Group716" + name + "_8f15"
            insert_at = stock.index(b"-/\n", stock.index(NEW_HEADER)) + 3
            opening = ("namespace " + namespace + "\n\n").encode()
            ending = ("\nend " + namespace + "\n").encode()
            wrapped = stock[:insert_at] + opening + stock[insert_at:] + ending
            restored = wrapped[:-len(ending)]
            assert restored[insert_at:insert_at + len(opening)] == opening
            restored = restored[:insert_at] + restored[insert_at + len(opening):]
            assert restored == stock
            assert restored.replace(NEW_HEADER, OLD_HEADER, 1) == raw
            record(DEST + "/Validation/" + name + ".lean", wrapped,
                   kind="validation", module="E107Group716Validation" + name + "_8f15",
                   namespace=namespace, theorem=namespace + ".OMA.solution",
                   transformation="Wrap the stock copy in one namespace after its module comment.",
                   namespace_insertion_offset=insert_at, stock_restored_exactly=True,
                   original_restored_exactly=True, **common)

    closure = f"""import E107Group716ValidationLeaf27_8f15
import E107Group716ValidationLeaf28_8f15
import E107Group716ValidationLeaf29_8f15

/-!
Verification assembly for the original cases 716 through 767.
Session {SESSION}.

The imported validation copies preserve the original l8f5 packaging,
3823 semantic bridge, 7759 research assembly, and all original
registered-parent, obstruction, solver, and certificate authors' credit.
This assembly supplies all three original reduction11 premises.
Its conclusion is only the original [716,768) range obligation.
-/

namespace E107Group716_8f15

theorem closed : {QUADRANT}.H3 :=
  {REDUCER}.main
    E107Group716Leaf27_8f15.OMA.solution
    E107Group716Leaf28_8f15.OMA.solution
    E107Group716Leaf29_8f15.OMA.solution

end E107Group716_8f15

""".encode()
    record(DEST + "/Validation/CloseGroup.lean", closure,
           kind="closure", module="E107Group716CloseGroup8f15",
           theorem="E107Group716_8f15.closed", target=QUADRANT + ".H3",
           range=[716, 768], new_hypotheses=0,
           proof="Apply the unchanged original reduction11.main to the three namespaced original solutions.")
    assert len(outputs) == 8

    prerequisites = []
    for path in ("lemmas/E107Session8f15/Root.lean",):
        data = read(CLAIM, path)
        if (repo / path).exists():
            assert (repo / path).read_bytes() == data
        prerequisites.append({"path": path, "commit": CLAIM, "bytes": len(data),
                              "sha256": sha(data), "git_blob": git_blob(data), "read_only": True})
    assert prerequisites[0]["sha256"] == "e1ad997a5e1c281e0af7dec198350da35de60b5804e46e5f74320f94f5e0a1f2"

    # The quadrant belongs to session8738; this task creates no quadrant copy.
    quadrant_owner_path = "lemmas/E107Session8738/PacketGroups/Group512/Quadrant.lean"
    quadrant_row = next(row for row in source_manifest["files"] if row.get("id") == "reduction08")
    quadrant_original = read(ORIGINAL, quadrant_row["source_path"])
    assert len(quadrant_original) == 98987
    assert sha(quadrant_original) == "e5f49f3da2e74fc61003e53e10fc3fbea9d56e75ca3b6f5dc397be6cbc2456aa"
    assert quadrant_original.count(OLD_HEADER) == 1
    expected_quadrant = quadrant_original.replace(OLD_HEADER, NEW_HEADER, 1)
    exists_at_claim = subprocess.run(
        ["git", "-C", str(repo), "cat-file", "-e", CLAIM + ":" + quadrant_owner_path],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    ).returncode == 0
    assert not exists_at_claim, "This source checkpoint records the quadrant as unpublished at its claim."
    prerequisites.append({
        "path": quadrant_owner_path,
        "owner_session": "sess-20261214-0409-8738",
        "owner_claim": "9a3b705db20075c899e7fd09c14b8b2ff919282d",
        "status_at_source_claim": "AWAITING_OWNER_PUBLICATION",
        "read_only": True,
        "copied_by_this_scope": False,
        "original_id": "reduction08",
        "original_commit": ORIGINAL,
        "original_source_path": quadrant_row["source_path"],
        "original_bytes": len(quadrant_original),
        "original_sha256": sha(quadrant_original),
        "expected_bytes_after_module_marker": len(expected_quadrant),
        "expected_sha256_after_module_marker": sha(expected_quadrant),
        "expected_git_blob_after_module_marker": git_blob(expected_quadrant),
        "module": quadrant_row["module"],
        "required_before_gate": "Bind and verify the owner's published immutable source; do not substitute a local copy.",
    })

    provenance = {
        "schema": "e107-group716-source-restoration-v1",
        "session_id": SESSION,
        "claim_commit": CLAIM,
        "scope": "e107_group716_canonical_completion_8f15",
        "original_packet_commit": ORIGINAL,
        "original_manifest_path": MANIFEST,
        "status": "SOURCE_RESTORATION_PASS_LEAN_NOT_EXECUTED",
        "source_count": 8,
        "stock_copies": 4,
        "namespace_copies": 3,
        "new_closures": 1,
        "group_range": [716, 768],
        "leaf_ranges": [[716, 730], [730, 743], [743, 768]],
        "canonical_import_closure_checked": False,
        "stock_accepted": False,
        "native_lean_checked": False,
        "independent_kernel_checked": False,
        "group_closed": False,
        "quadrant_publication_pending_at_source_claim": True,
        "read_only_prerequisites": prerequisites,
        "files": records,
    }
    outputs[EVIDENCE + "/source-manifest.json"] = (json.dumps(provenance, indent=2) + "\n").encode()
    report = f"""# Group716 exact source preparation

Session: `{SESSION}`. Scoped claim: `{CLAIM}`.
Original packet: `{ORIGINAL}`.

Prepared exactly eight Lean sources for cases `[716,768)`:
`Intermediate.lean`, `Leaf27.lean`, `Leaf28.lean`, `Leaf29.lean`,
the three corresponding `Validation/Leaf*.lean` copies, and
`Validation/CloseGroup.lean`.

The four stock copies differ from original reduction11 and leaves27–29
only by one inserted `!` in their opening module comment. Deleting that
marker restores every original byte and the original Git blob and SHA256.
Each validation leaf adds only one namespace opening after the module
comment and its matching closing command. Removing those additions
restores its stock copy exactly. All original private certificate data,
proof terms, imports, options, mathematical statements, and credits remain.

The new closure applies original `{REDUCER}.main` to the three namespaced
`OMA.solution` terms. Its exact conclusion is `{QUADRANT}.H3`, the original
third quadrant obligation `[716,768)`; it adds no hypothesis.

`source-manifest.json` records all eight immutable candidate identities,
the four original source mappings, wrapper modules, theorem names,
intervals, the unchanged Root, and the separately owned pending quadrant
prerequisite. Session8738 owns `reduction08` under claim
`9a3b705db20075c899e7fd09c14b8b2ff919282d`; its intended source is
`lemmas/E107Session8738/PacketGroups/Group512/Quadrant.lean`.
That path was unpublished at this source claim. This scope creates no
quadrant file. The genuine gate must bind and verify the owner's published
immutable source before acceptance. Reproduce this source comparison from
the repository root with:

```sh
python {EVIDENCE}/prepare_sources.py --check
```

Status: **source restoration passed; Lean has not been executed**.
No stock, native compiler, independent kernel, or Group716 acceptance is
claimed. The parent's separately reviewed genuine gate must establish
those results before this scope can be marked proved.
"""
    outputs[EVIDENCE + "/source-restoration.md"] = report.encode()

    for path, data in outputs.items():
        target = repo / path
        if target.exists():
            assert target.read_bytes() == data, "Existing output differs: " + path
        else:
            assert not args.check, "Missing output: " + path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
    print(json.dumps({"status": provenance["status"], "mode": "check" if args.check else "prepare",
                      "source_count": 8, "manifest_sha256": sha(outputs[EVIDENCE + "/source-manifest.json"]),
                      "source_bytes": sum(row["bytes"] for row in records),
                      "files": [{key: row[key] for key in ("path", "bytes", "sha256")} for row in records]}, indent=2))


if __name__ == "__main__":
    main()

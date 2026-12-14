#!/usr/bin/env python3
"""Prepare or check the nine scoped Group883 sources without running Lean."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess


SESSION = "sess-20261214-0409-8f15"
CLAIM = "b24c887a00477d12b73e83d365cf88ff9779b2ae"
ORIGINAL = "b6e1c930043bbd5dbd883a7db46735e5ce6b2135"
MANIFEST = "verification/e107-reduced-9538/session-n2xr/canonical-packet/source-freeze/source-manifest.json"
DEST = "lemmas/E107Session8f15/PacketGroups/Group883"
EVIDENCE = "verification/e107-reduced-9538/session-8f15/group883"
QUADRANT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H4_R2"
REDUCER = QUADRANT + "_H2_R1"
EXPECTED = {
    "reduction12": "d66e6709a510014c8470f9d5bb40a42bb75b03a7d1042a9430defd30ec08d6d8",
    "reduction14": "243d3c5bec82af11275c6f240bc7dd245971c3684301374364677769c6069eb8",
    "leaf33": "4fda4be3b43b1addf48e336fe8a3bda546a6953d077dff80b006cd12bb264d08",
    "leaf34": "fc4a1c3e33ea99e47a404ecf196b462a1892fa8d9268f1f4da4431fb0d32a306",
    "leaf35": "22fc77dd8edaf929322f74007d55da684b763b9b19d567873e6034c4265a19d5",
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

    for original_id in ("reduction12", "reduction14", "leaf33", "leaf34", "leaf35"):
        row = originals[original_id]
        raw = read(ORIGINAL, row["source_path"])
        assert sha(raw) == row["sha256"] == EXPECTED[original_id]
        assert len(raw) == row["bytes"]
        assert git_blob(raw) == row["git_blob"]
        assert raw.count(OLD_HEADER) == 1 and NEW_HEADER not in raw
        stock = raw.replace(OLD_HEADER, NEW_HEADER, 1)
        assert len(stock) == len(raw) + 1
        assert stock.replace(NEW_HEADER, OLD_HEADER, 1) == raw
        if original_id == "reduction12":
            name, module = "Quadrant", "OMAReductions." + QUADRANT[4:]
        elif original_id == "reduction14":
            name, module = "Intermediate", "OMAReductions." + REDUCER[4:]
        else:
            name = "Leaf" + original_id[4:]
            module = "E107Group883Original" + name + "_8f15"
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
               target=row["target"], hypothesis_count=row["hypothesis_count"],
               transformation="Insert one ! in the opening module comment; no other change.",
               original_restored_exactly=True, **common)

        if original_id not in ("reduction12", "reduction14"):
            namespace = "E107Group883" + name + "_8f15"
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
                   kind="validation", module="E107Group883Validation" + name + "_8f15",
                   namespace=namespace, theorem=namespace + ".OMA.solution",
                   transformation="Wrap the stock copy in one namespace after its module comment.",
                   namespace_insertion_offset=insert_at, stock_restored_exactly=True,
                   original_restored_exactly=True, **common)

    closure = f"""import E107Group883ValidationLeaf33_8f15
import E107Group883ValidationLeaf34_8f15
import E107Group883ValidationLeaf35_8f15

/-!
Verification assembly for the original cases 883 through 989.
Session {SESSION}.

The imported validation copies preserve the original l8f5 packaging,
3823 semantic bridge, 7759 research assembly, and all original
registered-parent, obstruction, solver, and certificate authors' credit.
This assembly supplies all three original reduction14 premises.
Its conclusion is only the original [883,990) range obligation.
-/

namespace E107Group883_8f15

theorem closed : {QUADRANT}.H2 :=
  {REDUCER}.main
    E107Group883Leaf33_8f15.OMA.solution
    E107Group883Leaf34_8f15.OMA.solution
    E107Group883Leaf35_8f15.OMA.solution

end E107Group883_8f15

""".encode()
    record(DEST + "/Validation/CloseGroup.lean", closure,
           kind="closure", module="E107Group883CloseGroup8f15",
           theorem="E107Group883_8f15.closed", target=QUADRANT + ".H2",
           range=[883, 990], new_hypotheses=0,
           proof="Apply the unchanged original reduction14.main to the three namespaced original solutions.")
    assert len(outputs) == 9

    prerequisites = []
    for path in ("lemmas/E107Session8f15/Root.lean",):
        data = read(CLAIM, path)
        if (repo / path).exists():
            assert (repo / path).read_bytes() == data
        prerequisites.append({"path": path, "commit": CLAIM, "bytes": len(data),
                              "sha256": sha(data), "git_blob": git_blob(data), "read_only": True})
    assert prerequisites[0]["sha256"] == "e1ad997a5e1c281e0af7dec198350da35de60b5804e46e5f74320f94f5e0a1f2"

    provenance = {
        "schema": "e107-group883-source-restoration-v1",
        "session_id": SESSION,
        "claim_commit": CLAIM,
        "scopes": ["e107_group883_canonical_completion_8f15", "e107_fourth_quadrant_original_reducer_8f15"],
        "original_packet_commit": ORIGINAL,
        "original_manifest_path": MANIFEST,
        "status": "SOURCE_RESTORATION_PASS_LEAN_NOT_EXECUTED",
        "source_count": 9,
        "stock_copies": 5,
        "namespace_copies": 3,
        "new_closures": 1,
        "group_range": [883, 990],
        "conditional_quadrant_range": [768, 990],
        "conditional_quadrant_hypotheses": 2,
        "unconditional_quadrant_proved": False,
        "group768_claimed": False,
        "leaf_ranges": [[883, 940], [940, 957], [957, 990]],
        "canonical_import_closure_checked": False,
        "stock_accepted": False,
        "native_lean_checked": False,
        "independent_kernel_checked": False,
        "group_closed": False,
        "read_only_prerequisites": prerequisites,
        "files": records,
    }
    outputs[EVIDENCE + "/source-manifest.json"] = (json.dumps(provenance, indent=2) + "\n").encode()
    report = f"""# Group883 exact source preparation

Session: `{SESSION}`. Scoped claim: `{CLAIM}`.
Original packet: `{ORIGINAL}`.

Prepared exactly nine Lean sources: the original conditional fourth-quadrant
`Quadrant.lean`, then for cases `[883,990)` the original
`Intermediate.lean`, `Leaf33.lean`, `Leaf34.lean`, `Leaf35.lean`,
the three corresponding `Validation/Leaf*.lean` copies, and
`Validation/CloseGroup.lean`.

The five stock copies differ from original reductions12/14 and leaves33–35
only by one inserted `!` in their opening module comment. Deleting that
marker restores every original byte and the original Git blob and SHA256.
Each validation leaf adds only one namespace opening after the module
comment and its matching closing command. Removing those additions
restores its stock copy exactly. All original private certificate data,
proof terms, imports, options, mathematical statements, and credits remain.

The new closure applies original `{REDUCER}.main` to the three namespaced
`OMA.solution` terms. Its exact conclusion is `{QUADRANT}.H2`, the original
fourth quadrant obligation `[883,990)`; it adds no hypothesis.

`source-manifest.json` records all nine immutable candidate identities,
the five original source mappings, wrapper modules, theorem names,
intervals, and the unchanged read-only Root prerequisite. The owned
fourth-quadrant copy retains exactly its two original hypotheses for
`[768,883)` and `[883,990)`; it does not prove either missing sibling or an
unconditional quadrant. Its early exact source reversal is recorded in
`quadrant-source.json`. Reproduce this source comparison from the repository
root with:

```sh
python {EVIDENCE}/prepare_sources.py --check
```

Status: **source restoration passed; Lean has not been executed**.
No stock, native compiler, independent kernel, or Group883 acceptance is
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
                      "source_count": 9, "manifest_sha256": sha(outputs[EVIDENCE + "/source-manifest.json"]),
                      "source_bytes": sum(row["bytes"] for row in records),
                      "files": [{key: row[key] for key in ("path", "bytes", "sha256")} for row in records]}, indent=2))


if __name__ == "__main__":
    main()

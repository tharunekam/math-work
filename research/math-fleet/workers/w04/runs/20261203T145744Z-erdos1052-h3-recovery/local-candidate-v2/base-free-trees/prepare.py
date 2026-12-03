#!/usr/bin/env python3
"""Prepare complete base-free GitHub Trees API request files from the immutable C2 objects."""
from collections import Counter
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parent / "basis.git"
HEAD = "c70e934a2b4605746b8c467079ff16b3a13d48e2"
PARENT = "fc3b32490b13830828225e2c908b8b77b3d5c074"
ROOT = "7d2d253bf4e22854f2b5e6bbaa1655dd55fd690a"
ROOT_PARENT = "0a0fb5601f9d0209f7c8a5925691fc1c2a554fa8"
PROOFS = "bd2d3a1277b5c9645d36135f75f3f96eca3bd243"
PROOFS_PARENT = "49fc6b03bd353b3def57165ea3eadf6763ea0443"
FILE = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3.lean"
BLOB = "842159e2f3c82cd74ea028bdf4c43f8f0d5d7acf"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def git(*args, raw=None):
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_NO_LAZY_FETCH="1", GIT_NO_REPLACE_OBJECTS="1", GIT_OPTIONAL_LOCKS="0")
    return subprocess.run(["git", "-C", str(REPO), "-c", "protocol.allow=never", *args],
                          input=raw, env=env, capture_output=True, check=True).stdout


def rows(oid):
    data = git("ls-tree", "-z", oid)
    result = []
    for piece in data.split(b"\0")[:-1]:
        header, name = piece.split(b"\t", 1)
        mode, kind, child = header.decode("ascii").split()
        require(name and b"/" not in name and name not in (b".", b".."), "invalid immediate name")
        result.append(dict(path=name.decode("utf-8"), mode=mode, type=kind, sha=child))
    require(len({r["path"] for r in result}) == len(result), "non-unique path")
    return result


def raw_tree(entries):
    def order(row):
        return row["path"].encode("utf-8") + (b"/" if row["type"] == "tree" else b"")
    return b"".join(row["mode"].lstrip("0").encode("ascii") + b" " + row["path"].encode("utf-8")
                    + b"\0" + bytes.fromhex(row["sha"]) for row in sorted(entries, key=order))


def pack(name, oid, entries):
    payload = json.dumps({"tree": entries}, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    path = HERE / (name + ".json")
    path.write_bytes(payload)
    obj = json.loads(path.read_bytes())
    require(set(obj) == {"tree"} and len(obj["tree"]) == len(entries), "incorrect POST body")
    require(all(set(row) == {"path", "mode", "type", "sha"} for row in obj["tree"]), "unrecognized entry")
    reconstructed = raw_tree(obj["tree"])
    require(reconstructed == git("cat-file", "tree", oid), "decoded POST entries differ from original Git tree")
    require(sha1(b"tree " + str(len(reconstructed)).encode() + b"\0" + reconstructed).hexdigest() == oid,
            "independently encoded Git tree ID differs")
    require(git("hash-object", "-t", "tree", "--stdin", raw=reconstructed).decode().strip() == oid, "Git hash differs")
    return {"entry_count": len(entries), "types": dict(Counter(r["type"] for r in entries)),
            "modes": dict(Counter(r["mode"] for r in entries)), "unique_referenced_objects": len({r["sha"] for r in entries}),
            "tree_sha": oid, "git_tree_bytes": len(reconstructed), "post_body_bytes": len(payload),
            "post_body_sha256": sha256(payload).hexdigest(), "post_body_file": path.name,
            "all_paths_immediate": True, "byte_identical_git_tree_reconstructed_from_payload": True}


def main():
    require(git("rev-parse", HEAD+"^", HEAD+"^{tree}", HEAD+":proofs", PARENT+"^{tree}", PARENT+":proofs")
            .decode().splitlines() == [PARENT, ROOT, PROOFS, ROOT_PARENT, PROOFS_PARENT], "unexpected C2 links")
    proofs, parent_proofs = rows(PROOFS), rows(PROOFS_PARENT)
    added = {"path": FILE, "mode": "100644", "type": "blob", "sha": BLOB}
    require([r for r in proofs if r != added] == parent_proofs and proofs.count(added) == 1, "non-target proof delta")
    require(not any(r["path"] == FILE for r in parent_proofs), "target present in parent")
    root, parent_root = rows(ROOT), rows(ROOT_PARENT)
    before = {"path": "proofs", "mode": "040000", "type": "tree", "sha": PROOFS_PARENT}
    after = {**before, "sha": PROOFS}
    require([before if r == after else r for r in root] == parent_root and root.count(after) == 1,
            "non-proofs delta in root")
    proof_raw = git("cat-file", "blob", BLOB)
    diff = git("diff-tree", "--no-commit-id", "--name-status", "--no-renames", "-r", PARENT, HEAD).decode().strip()
    require(diff == "A\tproofs/" + FILE, "unexpected full delta")
    record = {"candidate": HEAD, "canonical_parent": PARENT, "parent_root": ROOT_PARENT, "parent_proofs": PROOFS_PARENT,
              "delta": diff, "added_proof_bytes": len(proof_raw), "added_proof_blob": BLOB,
              "added_proof_sha256": sha256(proof_raw).hexdigest(), "root_edit": {"from": before, "to": after},
              "unchanged_parent_proof_entries": len(parent_proofs), "unchanged_root_immediate_entries": len(root)-1,
              "post_destination_if_authorized": "repos/tharunekam/open-math-agents/git/trees",
              "request_order": [pack("proofs", PROOFS, proofs), pack("root", ROOT, root)],
              "base_tree_supplied": False, "repository_or_remote_writes": False}
    (HERE/"identity.json").write_text(json.dumps(record, indent=2)+"\n")
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()

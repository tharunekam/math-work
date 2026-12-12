"""Prepare the exact owned Group163 sources; this script does not run Lean."""

import argparse
import difflib
import hashlib
import json
import re
from pathlib import Path


SESSION = "sess-20261211-2255-82f0"
CLAIM = "5fb47eb2eca1a9b7b8233eb8102524291afe6e02"
PREFIX = "verification/e107-reduced-9538/session-82f0/canonical-packet"
OWNED = "lemmas/E107Session82f0/PacketGroups/Group163"


def identity(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def block_end(raw, start):
    assert raw[start:start + 2] == b"/-"
    depth = 1
    i = start + 2
    while depth:
        assert i < len(raw)
        if raw[i:i + 2] == b"/-":
            depth += 1
            i += 2
        elif raw[i:i + 2] == b"-/":
            depth -= 1
            i += 2
        else:
            i += 1
    return i


def uncomment(raw):
    out = bytearray()
    i = 0
    while i < len(raw):
        if raw[i:i + 2] == b"/-":
            i = block_end(raw, i)
            out.extend(b" ")
        elif raw[i:i + 2] == b"--":
            j = raw.find(b"\n", i)
            i = len(raw) if j < 0 else j
        else:
            out.append(raw[i])
            i += 1
    return bytes(out)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--originals-dir", type=Path, required=True)
    args = parser.parse_args()
    repo = args.repo.resolve()
    evidence = repo / PREFIX / "group163/source-repair"
    claim = json.loads((repo / PREFIX / "group163/claim.json").read_bytes())
    assert claim["session_id"] == SESSION
    assert claim["claim_id"] == "e107_full_packet_group163_closure_82f0"
    assert claim["status"] == "CLAIMED_PREPARATION_ONLY"
    source_manifest = repo / PREFIX / "case373/gate/baseline/source-manifest.reference.json"
    rows = {row["id"]: row for row in json.loads(source_manifest.read_bytes())["files"]}
    prerequisites = []
    for row in claim["read_only_prerequisites"]:
        raw = (repo / row["path"]).read_bytes()
        assert identity(raw) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
        prerequisites.append({"path": row["path"], **identity(raw)})
    originals = {}
    fixed = {}
    written = []
    repairs = []
    wrappers = []
    patches = []

    def save(path, raw, role, before=None, before_path=None):
        destination = repo / path
        if destination.exists():
            assert destination.read_bytes() == raw, "Refusing to replace changed owned source: " + path
        else:
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(raw)
        code = uncomment(raw)
        assert b'"' not in code, "This scanner requires string-free candidate code"
        assert not re.search(rb"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", code)
        assert len(raw) <= 524288
        written.append({"path": path, "role": role, **identity(raw)})
        if before is not None:
            patches.append("".join(difflib.unified_diff(
                before.decode().splitlines(True), raw.decode().splitlines(True),
                fromfile=before_path, tofile=path, n=0)))

    for idx in ("03", "04"):
        key = "leaf" + str(idx)
        row = rows[key]
        raw = (args.originals_dir / (key + ".lean")).read_bytes()
        assert identity(raw) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
        assert b"/-!" not in raw
        offset = raw.index(b"/-") + 2
        amended = raw[:offset] + b"!" + raw[offset:]
        path = OWNED + "/Leaf" + str(idx) + ".lean"
        save(path, amended, "stock-compatible-original-leaf", raw, row["source_path"])
        assert amended[:offset] + amended[offset + 1:] == raw
        originals[idx] = raw
        fixed[idx] = (path, amended)
        repairs.append({"id": key, "original_source_commit": claim["original_source_commit"],
                        "original_source_path": row["source_path"], "original": identity(raw),
                        "owned_path": path, "owned": identity(amended),
                        "insertion_offset": offset, "inserted_ascii": "!",
                        "exact_inverse": True, "all_proof_data_and_credit_bytes_preserved": True,
                        "target": row["target"], "imports": row["imports"], "range": row["range"]})

    leaf05_path = "lemmas/E107Session82f0/PacketSmoke/Case255/Leaf.lean"
    fixed["05"] = (leaf05_path, (repo / leaf05_path).read_bytes())
    for idx in ("03", "04", "05"):
        row = rows["leaf" + str(idx)]
        source_path, raw = fixed[idx]
        namespace = "E107Group163Leaf" + str(idx) + "_82f0"
        module = "E107Group163ValidationLeaf" + str(idx) + "_82f0"
        start = raw.index(b"/-!")
        cut = block_end(raw, start)
        code = uncomment(raw)
        assert not re.search(rb"^\s*(?:namespace|end|section|open|export|variable)\b", code, re.M)
        assert re.findall(rb"^import (.+)$", code, re.M) == [s.encode() for s in row["imports"]]
        assert ("theorem OMA.solution : " + row["target"] + " := by").encode() in code
        prefix = ("\nnamespace " + namespace + "\n").encode()
        suffix = ("\nend " + namespace + "\n").encode()
        wrapped = raw[:cut] + prefix + raw[cut:] + suffix
        assert wrapped[:cut] + wrapped[cut + len(prefix):-len(suffix)] == raw
        path = OWNED + "/Validation/Leaf" + str(idx) + ".lean"
        save(path, wrapped, "validation-only-namespaced-leaf", raw, source_path)
        wrappers.append({"id": "wrapper" + str(idx), "path": path, **identity(wrapped),
                         "source_path": source_path, "source": identity(raw),
                         "namespace": namespace, "module": module,
                         "theorem": namespace + ".OMA.solution", "target": row["target"],
                         "imports": row["imports"], "range": row["range"],
                         "namespace_insertion_offset": cut, "inserted_prefix": prefix.decode(),
                         "appended_suffix": suffix.decode(), "exact_inverse": True,
                         "all_original_proof_data_and_credit_bytes_preserved": True})

    target = rows["reduction02"]["target"]
    reducer = rows["reduction02"]["theorem"]
    imports = [w["module"] for w in wrappers]
    theorem = "E107Group163_82f0.closed"
    text = "\n".join("import " + m for m in imports) + "\n\n"
    text += ("/-!\nVerification assembly for the original cases 163 through 255.\n"
             "Session sess-20261211-2255-82f0.\n\n"
             "The imported validation copies preserve the original l8f5 packaging,\n"
             "3823 semantic bridge, 7759 research assembly, and all original\n"
             "registered-parent, obstruction, solver, and certificate authors' credit.\n"
             "This assembly supplies all three original reduction02 premises.\n"
             "Its conclusion is only the original [163,256) range obligation.\n-/\n\n")
    text += "namespace E107Group163_82f0\n\n"
    text += "theorem closed : " + target + " :=\n  " + reducer + "\n"
    text += "\n".join("    " + w["theorem"] for w in wrappers) + "\n\nend E107Group163_82f0\n"
    closure_path = OWNED + "/Validation/CloseGroup.lean"
    save(closure_path, text.encode(), "validation-only-exact-group-composition", b"", "/dev/null")
    closure = {"path": closure_path, **identity(text.encode()), "module": "E107Group163CloseGroup82f0",
               "imports": imports, "theorem": theorem, "target": target,
               "reducer": reducer, "arguments": [w["theorem"] for w in wrappers],
               "hypothesis_count": 0, "range": [163, 256]}
    for row in prerequisites:
        assert identity((repo / row["path"]).read_bytes()) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
    evidence.mkdir(parents=True, exist_ok=True)
    (evidence / "source.patch").write_text("".join(patches))
    manifest = {"session_id": SESSION, "claim_commit": CLAIM,
                "status": "PREPARED_SOURCE_COPIES_AND_UNVERIFIED_GROUP_COMPOSITION",
                "original_source_commit": claim["original_source_commit"],
                "source_manifest": {"path": str(source_manifest.relative_to(repo)), **identity(source_manifest.read_bytes())},
                "read_only_prerequisites": prerequisites, "repairs": repairs,
                "wrappers": wrappers, "closure": closure, "written_sources": written,
                "source_patch": identity((evidence / "source.patch").read_bytes()),
                "zero_disallowed_code_tokens_after_comment_stripping": True,
                "proof_source_cap_bytes": 524288, "new_lean_execution": False,
                "group_proved": False, "all_990_proved": False, "publication_performed": False,
                "activation_prerequisites": ["Authenticated Group366 run48946068089 PASS",
                                             "Accepted read-only Case255 run48941261611 sources",
                                             "Independent source and gate reviews with exact native readback"]}
    (evidence / "repair.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({"status": manifest["status"], "written_sources": written,
                      "manifest": identity((evidence / "repair.json").read_bytes())}, indent=2))


if __name__ == "__main__":
    main()

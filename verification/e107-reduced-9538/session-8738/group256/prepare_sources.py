#!/usr/bin/env python3
"""Reproduce the claimed Group256 proof sources, with exact inverse checks."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
SESSION = "sess-20261214-0409-8738"
CLAIM_COMMIT = "8f83c5658fc8c767bd6a825dbb3789d22f36cd8c"
OWNED = "lemmas/E107Session8738/PacketGroups/Group256"
ROOT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2"
QUADRANT = ROOT + "_H2_R2"
INTERMEDIATE = QUADRANT + "_H1_R1"


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def block_end(raw, start):
    assert raw[start:start + 2] == b"/-"
    depth, pos = 1, start + 2
    while depth:
        assert pos < len(raw), "Unclosed comment"
        if raw[pos:pos + 2] == b"/-":
            depth, pos = depth + 1, pos + 2
        elif raw[pos:pos + 2] == b"-/":
            depth, pos = depth - 1, pos + 2
        else:
            pos += 1
    return pos


def code_only(raw):
    out, pos = bytearray(), 0
    while pos < len(raw):
        if raw[pos:pos + 2] == b"/-":
            pos = block_end(raw, pos)
            out.extend(b" ")
        elif raw[pos:pos + 2] == b"--":
            end = raw.find(b"\n", pos)
            pos = len(raw) if end < 0 else end
        else:
            out.append(raw[pos])
            pos += 1
    return bytes(out)


def main():
    claim = json.loads((HERE / "claim.json").read_bytes())
    assert claim["session_id"] == SESSION and claim["status"] == "CLAIMED"
    assert claim["owned_source_prefix"] == OWNED + "/"
    claim_raw = subprocess.check_output(["git", "-C", str(REPO), "show",
                                        CLAIM_COMMIT + ":" + str((HERE / "claim.json").relative_to(REPO))])
    assert claim_raw == (HERE / "claim.json").read_bytes()
    written, originals = [], []

    def save(path, raw, **info):
        assert path.startswith(OWNED + "/")
        assert len(raw) <= 524288
        code = code_only(raw)
        assert b'"' not in code, "This bounded source scan assumes no string literals"
        assert not re.search(rb"\b(?:sorry|admit|axiom|native_decide|unsafe|run_tac|run_elab)\b", code)
        dst = REPO / path
        if dst.exists():
            assert dst.read_bytes() == raw, "Refusing to overwrite changed source: " + path
        else:
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(raw)
        imports = [m.decode() for m in re.findall(rb"^import (.+)$", code, re.M)]
        written.append({"path": path, **identity(raw), "imports": imports, **info})

    for index, row in enumerate(claim["frozen_inputs"]):
        original = subprocess.check_output(["git", "-C", str(REPO), "show", CLAIM_COMMIT + ":" + row["path"]])
        assert identity(original) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
        assert b"/-!" not in original
        insertion = original.index(b"/-") + 2
        amended = original[:insertion] + b"!" + original[insertion:]
        assert amended[:insertion] + amended[insertion + 1:] == original
        suffix = "Intermediate.lean" if index == 0 else "Leaf" + str(index + 5).zfill(2) + ".lean"
        source_path = OWNED + "/" + suffix
        ident = "intermediate" if index == 0 else "leaf" + str(index + 5).zfill(2)
        target = QUADRANT + ".H1" if index == 0 else INTERMEDIATE + ".H" + str(index)
        save(source_path, amended, id=ident, role="stock-compatible-original",
             target=target, original_source_path=row["path"], original=identity(original),
             inserted_header_byte="!", insertion_offset=insertion, exact_inverse=True,
             all_original_proof_data_and_credit_bytes_preserved=True)
        originals.append({**row, "owned_path": source_path, "owned": identity(amended)})
        if index == 0:
            assert ("theorem main : H1 → H2 → H3 → H4 → " + target + " := by").encode() in amended
            continue
        number = str(index + 5).zfill(2)
        namespace = "E107Group256Leaf" + number + "_8738"
        module = "E107Group256ValidationLeaf" + number + "_8738"
        code = code_only(amended)
        assert not re.search(rb"^\s*(?:namespace|end|section|open|export|variable)\b", code, re.M)
        assert ("theorem OMA.solution : " + target + " := by").encode() in code
        cut = block_end(amended, amended.index(b"/-!"))
        before = ("\nnamespace " + namespace + "\n").encode()
        after = ("\nend " + namespace + "\n").encode()
        wrapped = amended[:cut] + before + amended[cut:] + after
        assert wrapped[:cut] + wrapped[cut + len(before):-len(after)] == amended
        save(OWNED + "/Validation/Leaf" + number + ".lean", wrapped,
             id="wrapper" + number, role="validation-only-namespaced-original", module=module,
             namespace=namespace, theorem=namespace + ".OMA.solution", target=target,
             original_owned_path=source_path, namespace_insertion_offset=cut,
             inserted_prefix=before.decode(), appended_suffix=after.decode(), exact_inverse=True,
             all_original_proof_data_and_credit_bytes_preserved=True,
             range=claim["original_leaf_intervals"][index - 1])

    modules = ["E107Group256ValidationLeaf" + str(n).zfill(2) + "_8738" for n in range(6, 10)]
    closure = "\n".join("import " + name for name in modules) + "\n\n"
    closure += """/-!
Exact composition of the original cases 256 through 365.
Session sess-20261214-0409-8738.

The four imported namespace copies preserve all original certificate data,
proof terms, hypotheses and source attribution. W9061580/W9061629, b95b,
92ea, a639, 3823, 7759, l8f5, n2xr and every original registered-parent,
obstruction, selection, classification, solver and certificate author retain
credit. This theorem supplies all four original interval premises to the
original reduction. It has no additional hypothesis.
-/

namespace E107Group256_8738

"""
    closure += "theorem closed : " + QUADRANT + ".H1 :=\n  " + INTERMEDIATE + ".main\n"
    closure += "\n".join("    E107Group256Leaf" + str(n).zfill(2) + "_8738.OMA.solution" for n in range(6, 10))
    closure += "\n\nend E107Group256_8738\n"
    save(OWNED + "/Validation/CloseGroup.lean", closure.encode(), id="closure",
         role="unconditional-original-interval-composition", module="E107Group256CloseGroup8738",
         theorem="E107Group256_8738.closed", target=QUADRANT + ".H1", range=[256, 366])
    assert len(written) == 10
    prerequisites = []
    for path in ("lemmas/E107Session82f0/Prototype/Root.lean",
                 "lemmas/E107Session82f0/PacketSmoke/Case373/Quadrant.lean"):
        raw = subprocess.check_output(["git", "-C", str(REPO), "show", CLAIM_COMMIT + ":" + path])
        if (REPO / path).exists():
            assert (REPO / path).read_bytes() == raw
        prerequisites.append({"path": path, **identity(raw), "read_only": True})
    manifest = {"session_id": SESSION, "claim_commit": CLAIM_COMMIT,
                "status": "PREPARED_PENDING_EXACT_STOCK_AND_NATIVE_CHECKS",
                "exact_interval": [256, 366], "original_source_commit": CLAIM_COMMIT,
                "original_bank_checkpoint": claim["original_bank_checkpoint"],
                "originals": originals, "read_only_prerequisites": prerequisites,
                "written_sources": written, "new_lean_execution": False,
                "group_proved": False, "all_990_proved": False, "publication_performed": False}
    (HERE / "source-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({"status": manifest["status"], "sources": len(written),
                      "largest_source_bytes": max(row["bytes"] for row in written),
                      "source_manifest": identity((HERE / "source-manifest.json").read_bytes())}, indent=2))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Reproduce owned Group768 originals and exact namespace composition."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
SESSION = "sess-20261214-0409-8738"
CLAIM_COMMIT = "430b2d76cd953ad1cdadbd62f4248567b7d631cb"
CLAIM_SHA = "62adb60f13a2f71369edfa8774a8e83558201581971609e69fe4943461a8b97a"
OWNED = "lemmas/E107Session8738/PacketGroups/Group768"
ROOT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2"
QUADRANT = ROOT + "_H4_R2"
INTERMEDIATE = QUADRANT + "_H1_R1"
NUMBERS = [30, 31, 32]
INTERVALS = [[768, 793], [793, 823], [823, 883]]


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def read_git(commit, path):
    return subprocess.check_output(["git", "-C", str(REPO), "show", commit + ":" + path])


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
    claim_raw = (HERE / "claim.json").read_bytes()
    assert identity(claim_raw)["sha256"] == CLAIM_SHA
    assert read_git(CLAIM_COMMIT, str((HERE / "claim.json").relative_to(REPO))) == claim_raw
    claim = json.loads(claim_raw)
    assert claim["session_id"] == SESSION and claim["owned_source_prefix"] == OWNED + "/"
    assert claim["status"] in ("CLAIMED", "CLAIMED_PENDING_REMOTE_READBACK")
    assert claim["exact_interval"] == [768, 883]
    assert claim["original_leaf_numbers"] == NUMBERS and claim["original_leaf_intervals"] == INTERVALS
    # The immutable claim was pushed, immediately fetched and read back before authoring.
    ledger = read_git(CLAIM_COMMIT, "SWARM_STATE.md").decode()
    assert "CLAIMED(" + SESSION + ", " in ledger
    assert "e107_group768_canonical_completion_8738" in ledger
    assert [r["id"] for r in claim["frozen_inputs"]] == ["quadrant", "intermediate", *["leaf" + str(n) for n in NUMBERS]]
    written, originals, references = [], [], []

    def save(path, raw, **info):
        assert path.startswith(OWNED + "/") and len(raw) <= 524288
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

    for row in claim["frozen_inputs"]:
        original = read_git(row["source_commit"], row["path"])
        assert identity(original) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
        assert read_git(CLAIM_COMMIT, row["path"]) == original
        assert read_git(claim["original_bank_checkpoint"], row["path"]) == original
        assert all(declaration.encode() in original for declaration in row["contract_declarations"])
        if row["id"] == "quadrant":
            assert row["role"] == "read-only-original-fourth-quadrant-reference-peer-owned"
            references.append({**row, "read_only": True, "source_written_by_this_builder": False})
            continue
        assert b"/-!" not in original
        insertion = original.index(b"/-") + 2
        amended = original[:insertion] + b"!" + original[insertion:]
        assert amended[:insertion] + amended[insertion + 1:] == original
        ident = row["id"]
        is_reduction = ident == "intermediate"
        suffix = ident.capitalize() + ".lean" if is_reduction else "Leaf" + ident[4:] + ".lean"
        source_path = OWNED + "/" + suffix
        if is_reduction:
            namespace = INTERMEDIATE
            target = QUADRANT + ".H1"
            premises = 3
            literal_type = " → ".join([namespace + ".H" + str(n) for n in range(1, premises + 1)] + [target])
            expected_decl = "theorem main : " + " → ".join(["H" + str(n) for n in range(1, premises + 1)] + [target]) + " := by"
            assert expected_decl.encode() in amended
            module, theorem = namespace.replace("OMA.", "OMAReductions.", 1), namespace + ".main"
        else:
            number = int(ident[4:])
            premise = NUMBERS.index(number) + 1
            target, premises = INTERMEDIATE + ".H" + str(premise), 0
            module, theorem = "E107Group768OriginalLeaf" + str(number) + "_8738", "OMA.solution"
            literal_type = target
            assert ("theorem OMA.solution : " + target + " := by").encode() in amended
        destination = ("reductions/" if is_reduction else "proofs/") + Path(row["path"]).name
        save(source_path, amended, id=ident, role="stock-compatible-original", module=module,
             theorem=theorem, target=target, hypothesis_count=premises, literal_type=literal_type,
             upstream_path=destination, range=row["range"], original_source_path=row["path"],
             original=identity(original), inserted_header_byte="!", insertion_offset=insertion,
             exact_inverse=True, all_original_proof_data_and_credit_bytes_preserved=True)
        originals.append({**row, "owned_path": source_path, "owned": identity(amended)})
        if is_reduction:
            continue
        namespace = "E107Group768Leaf" + str(number) + "_8738"
        module = "E107Group768ValidationLeaf" + str(number) + "_8738"
        code = code_only(amended)
        assert not re.search(rb"^\s*(?:namespace|end|section|open|export|variable)\b", code, re.M)
        cut = block_end(amended, amended.index(b"/-!"))
        before = ("\nnamespace " + namespace + "\n").encode()
        after = ("\nend " + namespace + "\n").encode()
        wrapped = amended[:cut] + before + amended[cut:] + after
        assert wrapped[:cut] + wrapped[cut + len(before):-len(after)] == amended
        save(OWNED + "/Validation/Leaf" + str(number) + ".lean", wrapped,
             id="wrapper" + str(number), role="validation-only-namespaced-original", module=module,
             namespace=namespace, theorem=namespace + ".OMA.solution", target=target,
             hypothesis_count=0, literal_type=target, original_owned_path=source_path,
             namespace_insertion_offset=cut, inserted_prefix=before.decode(), appended_suffix=after.decode(),
             exact_inverse=True, all_original_proof_data_and_credit_bytes_preserved=True, range=row["range"])

    modules = ["E107Group768ValidationLeaf" + str(n) + "_8738" for n in NUMBERS]
    closure = "\n".join("import " + name for name in modules) + "\n\n"
    closure += """/-!
Exact composition of the original cases 768 through 882.
Session sess-20261214-0409-8738.

The three imported namespace copies preserve all original certificate data,
proof terms, hypotheses and source attribution. W9061580/W9061629, b95b,
92ea, a639, 3823, 7759, l8f5, n2xr, 82f0 and every original registered-parent,
obstruction, selection, classification, solver and certificate author retain
credit. The shared Root representation repair and conditional fourth-quadrant
reducer remain owned by 8f15.
This theorem supplies all three original interval premises to the original
reduction. It has no additional hypothesis. The remaining fourth-quadrant
premise remains a separate obligation.
-/

namespace E107Group768_8738

"""
    closure += "theorem closed : " + QUADRANT + ".H1 :=\n  " + INTERMEDIATE + ".main\n"
    closure += "\n".join("    E107Group768Leaf" + str(n) + "_8738.OMA.solution" for n in NUMBERS)
    closure += "\n\nend E107Group768_8738\n"
    assert claim["intended_group_target"] == QUADRANT + ".H1"
    save(OWNED + "/Validation/CloseGroup.lean", closure.encode(), id="closure",
         role="unconditional-original-interval-composition", module="E107Group768CloseGroup8738",
         theorem="E107Group768_8738.closed", target=QUADRANT + ".H1", literal_type=QUADRANT + ".H1",
         hypothesis_count=0, range=[768, 883])
    assert len(written) == 8
    assert not (REPO / OWNED / "Quadrant.lean").exists()
    assert sorted(str(Path(r["path"]).relative_to(OWNED)) for r in written) == sorted(claim["owned_sources"])
    prerequisites = []
    for row in claim["read_only_prerequisites"]:
        if row["source_commit"] is None:
            assert row["owner"] == "sess-20261214-0409-8f15"
            assert row["status"] == "AWAITING_PEER_SOURCE_CHECKPOINT"
            assert row["expected_original_sha256"] == references[0]["sha256"]
            prerequisites.append({**row, "read_only": True})
            continue
        raw = read_git(row["source_commit"], row["path"])
        assert identity(raw) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
        assert read_git(CLAIM_COMMIT, row["path"]) == raw
        if (REPO / row["path"]).exists():
            assert (REPO / row["path"]).read_bytes() == raw
        prerequisites.append({**row, "read_only": True})
    manifest = {
        "session_id": SESSION, "claim_commit": CLAIM_COMMIT, "claim_sha256": CLAIM_SHA,
        "status": "PREPARED_PENDING_PEER_QUADRANT_BINDING_AND_EXACT_LEAN_CHECKS", "exact_interval": [768, 883],
        "conditional_quadrant_interval": [768, 990],
        "other_quadrant_premises_not_discharged": [[883, 990]],
        "original_source_commit": claim["frozen_original_source_commit"],
        "original_bank_checkpoint": claim["original_bank_checkpoint"], "originals": originals,
        "read_only_prerequisites": prerequisites, "read_only_original_references": references,
        "pending_read_only_prerequisites": [r["path"] for r in prerequisites if r["source_commit"] is None],
        "peer_quadrant_source_written_or_claimed": False, "written_sources": written,
        "new_lean_execution": False, "group_proved": False, "full_quadrant_proved": False,
        "all_990_proved": False, "publication_performed": False
    }
    (HERE / "source-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({"status": manifest["status"], "sources": len(written),
                      "largest_source_bytes": max(row["bytes"] for row in written),
                      "source_manifest": identity((HERE / "source-manifest.json").read_bytes())}, indent=2))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Authenticate the immutable peer-owned root delta expansion and current static lint."""
from pathlib import Path
import datetime
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
GROUP = HERE.parents[1]
REPO = GROUP.parents[3]
OMA = REPO.parent / "oma"
OVERLAY = REPO.parent / "audit/group256-peer-root-lint-8738/overlay"
PEER_COMMIT = "ae6d33ac2615c421cf86405e6ba7f2945247c779"
PEER_PATH = "lemmas/E107Session8f15/Root.lean"
PEER_SHA = "e1ad997a5e1c281e0af7dec198350da35de60b5804e46e5f74320f94f5e0a1f2"
OLD_COMMIT = "8f83c5658fc8c767bd6a825dbb3789d22f36cd8c"
OLD_PATH = "lemmas/E107Session82f0/Prototype/Root.lean"
CURRENT = "cbfc926c659efff8efbed5ce5b9bbbbc96d38f7a"
ROOT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2"
PARENT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1"
TARGET = "reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R2.lean"


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def get(repo, ref, path):
    return subprocess.check_output(["git", "-C", str(repo), "show", ref + ":" + path])


def save_exact(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == raw, "Refusing to overwrite different bytes: " + str(path)
    else:
        path.write_bytes(raw)


def local_count(code):
    pattern = re.compile(r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:set_option\s+\S+\s+\S+\s+in\s+)*"
                         r"(?:(?:private|protected|noncomputable|partial|nonrec|scoped|local)\s+)*"
                         r"(def|abbrev|instance|structure|class|inductive|opaque|theorem|lemma|example|end|namespace|section|open|variable)\b"
                         r"[ \t]*([^\s:({\[⦃]*)", re.M)
    found = {}
    for match in pattern.finditer(code):
        kind, name = match.groups()
        if kind == "def" and re.fullmatch(r"H[1-9]", name):
            continue
        if kind in ("def", "abbrev", "instance", "structure", "class", "inductive", "opaque") and name:
            found[name.split(".")[-1]] = kind
    return len(found)


def main():
    old = get(REPO, OLD_COMMIT, OLD_PATH)
    new = get(REPO, PEER_COMMIT, PEER_PATH)
    assert identity(old)["sha256"] == "e75848b7f627a9191da6bddb32df06ed577527ff3f27bee609d4b94183befb08"
    assert identity(new) == {"bytes": 322143, "sha256": PEER_SHA, "git_blob": "6fb29295a576e9150d58b399930e0c6f0d6d208c"}
    assert (REPO / PEER_PATH).read_bytes() == new
    assert (REPO / OLD_PATH).read_bytes() == old
    readback_path = REPO.parent / "audit/e107-peer-root-8738/readback.json"
    readback_raw = readback_path.read_bytes()
    readback = json.loads(readback_raw)
    assert readback["status"] == "PASS_COMPLETE_NATIVE_PEER_SOURCE_AND_REVIEW_READBACK"
    assert readback["source_commit"] == PEER_COMMIT
    assert readback["review_commit"] == "2f25f5b3e08fd3afc9798fc12ffa59cc8e285f7f"
    assert readback["peer_source_modified"] is readback["lean_accepted"] is False
    assert len(readback["files"]) == 5
    for item in readback["files"]:
        original_item = get(REPO, item["commit"], item["path"])
        assert original_item == Path(item["local_path"]).read_bytes()
        assert identity(original_item) == {k: item[k] for k in ("bytes", "sha256", "git_blob")}

    # This independent transformation was derived from the original source, not the peer builder.
    pattern = rb"^private def (atomBlock[0-9]+to[0-9]+) : Segment Atom := (Segment\.leaf [^\n]+)\n"
    matches = list(re.finditer(pattern, old, re.M))
    assert len(matches) == 128
    assert len({m.group(1) for m in matches}) == len({m.group(2) for m in matches}) == 128
    expanded = re.sub(pattern, b"", old, flags=re.M)
    inlinings = []
    for match in matches:
        name, rhs = match.groups()
        assert len(re.findall(rb"\b" + re.escape(name) + rb"\b", old)) == 2
        expanded, count = re.subn(rb"\b" + re.escape(name) + rb"\b", lambda _: b"(" + rhs + b")", expanded)
        assert count == 1
        inlinings.append({"name": name.decode(), "original_line": old[:match.start()].count(b"\n") + 1,
                          "declaration": identity(match.group(0)), "rhs": identity(rhs),
                          "original_definition_count": 1, "original_use_count": 1})
    assert expanded == new
    reversed_without_declarations = new
    for match in matches:
        name, rhs = match.groups()
        parenthesized = b"(" + rhs + b")"
        assert reversed_without_declarations.count(parenthesized) == 1
        reversed_without_declarations = reversed_without_declarations.replace(parenthesized, name, 1)
    assert reversed_without_declarations == re.sub(pattern, b"", old, flags=re.M)
    deleted_lines = {m.group(0) for m in matches}
    remaining = iter(reversed_without_declarations.splitlines(keepends=True))
    recovered = b"".join(line if line in deleted_lines else next(remaining) for line in old.splitlines(keepends=True))
    assert next(remaining, None) is None and recovered == old
    assert len(re.findall(rb"^private def atomBlock\w+ : Segment Atom := Segment\.join ", new, re.M)) == 127

    helper_path = HERE.parent / "review_sources.py"
    spec = importlib.util.spec_from_file_location("independent_source_comment_scanner", helper_path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    old_code, new_code = helper.without_comments(old), helper.without_comments(new)
    assert local_count(old_code) == 410 and local_count(new_code) == 282
    assert not re.search(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|run_tac|run_elab)\b", new_code)
    imported = re.findall(r"^import ([A-Za-z0-9_.]+)\s*$", new_code, re.M)
    assert imported == re.findall(r"^import ([A-Za-z0-9_.]+)\s*$", old_code, re.M)
    assert imported == [PARENT.replace("OMA.", "OMAReductions.", 1)]
    namespace_header = ("namespace " + ROOT + "\n").encode()
    assert old.count(namespace_header) == new.count(namespace_header) == 1
    public_tail = old[old.index(namespace_header):]
    assert public_tail == new[new.index(namespace_header):]
    statements = re.findall(r"^def (H[1-4]) : Prop := ([^\n]+)$", public_tail.decode(), re.M)
    assert statements == [("H1", "∀ i : Nat, i < 256 → E107Copy91.Refuted i"),
                          ("H2", "∀ i : Nat, 256 ≤ i → i < 512 → E107Copy91.Refuted i"),
                          ("H3", "∀ i : Nat, 512 ≤ i → i < 768 → E107Copy91.Refuted i"),
                          ("H4", "∀ i : Nat, 768 ≤ i → i < 990 → E107Copy91.Refuted i")]
    main_type = re.search(r"theorem main : (.*?) := by", public_tail.decode(), re.S).group(1)
    assert " ".join(main_type.split()) == "H1 → H2 → H3 → H4 → " + PARENT + ".H2"

    previous = json.loads((HERE.parent / "current-lint/review.json").read_bytes())
    inputs = []
    for row in previous["inputs"]:
        raw = get(OMA, CURRENT, row["path"])
        assert identity(raw) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
        save_exact(OVERLAY / row["path"], raw)
        inputs.append(row)
    save_exact(OVERLAY / TARGET, new)
    argv = [sys.executable, "-I", "tools/lint.py", TARGET, "data/catalog.json"]
    began = time.monotonic()
    result = subprocess.run(argv, cwd=OVERLAY, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=150)
    seconds = time.monotonic() - began
    (HERE / "lint.stdout").write_bytes(result.stdout)
    (HERE / "lint.stderr").write_bytes(result.stderr)
    verdict = json.loads(result.stdout)
    assert result.returncode == 0 and verdict["ok"] is True and verdict["errors"] == []
    assert result.stderr == b""
    assert verdict["file"] == TARGET and verdict["type"] == "reduction"
    assert verdict["module"] == ROOT.replace("OMA.", "OMAReductions.", 1)
    assert verdict["target"] == PARENT + ".H2" and verdict["theorem"] == ROOT + ".main"
    assert len(verdict["hypotheses"]) == 4
    for key in ("type", "problem", "kind", "polarity", "theorem", "imports", "target", "module", "hypotheses"):
        assert verdict.get(key) == previous["stages"][0]["verdict"].get(key), key
    for row in inputs:
        assert identity((OVERLAY / row["path"]).read_bytes()) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
    assert (REPO / PEER_PATH).read_bytes() == (OVERLAY / TARGET).read_bytes() == new
    assert (REPO / OLD_PATH).read_bytes() == old
    detail_path = HERE / "inlinings.json"
    detail_path.write_text(json.dumps(inlinings, indent=2) + "\n")
    report = {
        "status": "PEER_ROOT_STATIC_SOURCE_AND_CURRENT_LINT_REVIEW_PASS",
        "reviewer": "/root/audit_prs", "session_id": "sess-20261214-0409-8738",
        "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "peer_source_checkpoint": PEER_COMMIT, "peer_owner": "sess-20261214-0409-8f15",
        "source": {"path": PEER_PATH, **identity(new)},
        "original": {"commit": OLD_COMMIT, "path": OLD_PATH, **identity(old)},
        "steward_native_readback": {"path": str(readback_path), **identity(readback_raw),
                                   "five_source_and_review_files_independently_authenticated": True,
                                   "peer_review_commit": readback["review_commit"]},
        "review_script": identity(Path(__file__).read_bytes()),
        "inlinings": {"path": str(detail_path.relative_to(REPO)), **identity(detail_path.read_bytes())},
        "exact_reversible_unique_use_delta_expansions": 128,
        "retained_join_definitions": 127,
        "only_source_change": "Delete 128 private Segment.leaf definitions and substitute each original RHS, parenthesized, at its single use. The independent transformation reproduces every peer byte and the inverse recovers every original byte.",
        "proof_data_rfl_witnesses_and_source_credit_bytes_preserved": True,
        "public_namespace_and_all_public_contract_bytes_unchanged": True,
        "public_namespace_tail": identity(public_tail),
        "imports": imported, "module": ROOT.replace("OMA.", "OMAReductions.", 1),
        "main_theorem": ROOT + ".main",
        "literal_main_type": " → ".join([ROOT + ".H" + str(i) for i in range(1, 5)] + [PARENT + ".H2"]),
        "target": PARENT + ".H2", "hypothesis_count": 4,
        "local_definition_count": {"original": 410, "peer": 282, "current_limit": 300},
        "current_lint": {"upstream_pin": CURRENT, "argv": argv, "cwd": str(OVERLAY),
                         "exit_code": result.returncode, "seconds": round(seconds, 3),
                         "stdout": identity(result.stdout), "stderr": identity(result.stderr),
                         "verdict": verdict, "inputs": inputs, "all_input_and_source_hashes_unchanged": True},
        "peer_source_edited": False, "historical_root_edited": False,
        "group256_ten_sources_edited": False, "historical_source_manifest_edited": False,
        "lean_executed": False, "CI_executed": False, "kernel_acceptance_claimed": False,
        "root_problem_proved": False, "all_990_proved": False,
        "suitable_as_pinned_candidate_for_unchanged_first_stock_root_check": True,
        "limitations": ["Static source/contract review and current lint pass do not establish kernel acceptance.",
                        "The unchanged first stock-root stage must verify this candidate before descendant verification.",
                        "This changes only a private data representation; it supplies none of the four root premises."]}
    destination = HERE / "review.json"
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "report": str(destination.relative_to(REPO)),
                      "identity": identity(destination.read_bytes()), "current_lint_exit": result.returncode,
                      "source_bytes": len(new), "local_definitions": 282}, indent=2))


if __name__ == "__main__":
    main()

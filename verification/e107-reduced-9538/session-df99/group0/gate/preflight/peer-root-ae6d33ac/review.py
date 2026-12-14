#!/usr/bin/env python3
"""Independent, read-only review of peer 8f15's E107 Root for Group0.

The only writes are review outputs and an isolated linter staging directory.
This does not author a Lean derivative, mutate a repository, or claim a proof.
Full canonical Lean compilation/kernel replay remains a separate gate.
"""
from __future__ import annotations

import argparse
import ast
import datetime as dt
import difflib
import hashlib
import json
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

SESSION = "sess-20261214-0410-df99"
ORIGINAL_COMMIT = "e9385ad69b934122ba3a13d4e53b5faefb493192"
ORIGINAL_PATH = "lemmas/E107Session82f0/Prototype/Root.lean"
ORIGINAL_SHA256 = "e75848b7f627a9191da6bddb32df06ed577527ff3f27bee609d4b94183befb08"
PEER_PATH = "lemmas/E107Session8f15/Root.lean"
LINT_SHA256 = "645bbcc96e42ac63cff41ed7d66c285e5e08a56fed3b77a5731b5b5557f6f044"
UPSTREAM = "9c31fa9240be259eb46ebd66c2505f6af880de44"
ROOT_STAGE = "reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R2.lean"
ROW = re.compile(r"^private def (atomBlock(\d+)to(\d+)) : Segment Atom := (Segment\.(leaf|join) [^\n]+)\n", re.M)


def identity(raw: bytes) -> dict:
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def git_read(repo: Path, commit: str, path: str) -> bytes:
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise ValueError("An immutable full 40-character commit is required")
    return subprocess.check_output(["git", "show", f"{commit}:{path}"], cwd=repo)


def save_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")


def trusted_lexer(lint: str):
    # Extract exactly the authenticated current lexer's definitions, not a new lexer.
    a = lint.index("# ---- Lean 4 lexer (begin")
    b = lint.index("\ndef hypotheses", a)
    namespace = {"re": re, "errors": []}
    exec(compile(lint[a:b], "<authenticated-current-lexer-excerpt>", "exec"), namespace)
    assignment = next(node for node in ast.walk(ast.parse(lint))
                      if isinstance(node, ast.Assign)
                      and any(isinstance(t, ast.Name) and t.id == "head_re" for t in node.targets))
    head_re = eval(compile(ast.Expression(assignment.value), "<authenticated-head-regex>", "eval"), {"re": re})

    def scan(text: str):
        namespace["errors"].clear()
        code = namespace["strip_comments"](text)
        return code, list(namespace["errors"])

    return scan, head_re


def inventory(text: str, scan, head_re) -> dict:
    code, lexical_errors = scan(text)
    heads = list(head_re.finditer(code))
    local, declarations = {}, []
    for j, h in enumerate(heads):
        kind, name = h.groups()
        end = heads[j + 1].start() if j + 1 < len(heads) else len(code)
        body = code[h.end():end]
        if kind in ("def", "abbrev", "instance", "structure", "class", "inductive", "opaque") and name:
            if not (kind == "def" and re.fullmatch(r"H[1-9]", name)):
                local[name.split(".")[-1]] = body
        if kind in ("def", "abbrev", "instance", "structure", "class", "inductive", "opaque", "theorem", "lemma"):
            declarations.append({"kind": kind, "name": name, "header": code[h.start():h.end()] + body.split(":=", 1)[0]})
    return {"local_definition_count": len(local), "local_names": sorted(local),
            "declarations": declarations, "lexical_errors": lexical_errors}


def parse_term(s: str, at: int = 0):
    """Parse just the deliberately restricted Segment table grammar in this Root."""
    while at < len(s) and s[at].isspace():
        at += 1
    if s.startswith("(", at):
        term, at = parse_term(s, at + 1)
        while at < len(s) and s[at].isspace():
            at += 1
        assert s[at:at + 1] == ")", s[at:at + 80]
        return term, at + 1
    ref = re.match(r"atomBlock\d+to\d+", s[at:])
    if ref:
        return ("ref", ref[0]), at + len(ref[0])
    leaf = re.match(r"Segment\.leaf (\d+) \[([^\]]*)\] rfl", s[at:])
    if leaf:
        values = tuple(x.strip() for x in leaf[2].split(","))
        assert len(values) == int(leaf[1])
        assert all(re.fullmatch(r"\.[A-Za-z]+(?: \d+)*", v) for v in values)
        return ("leaf", int(leaf[1]), values), at + len(leaf[0])
    join = re.match(r"Segment\.join (\d+) ", s[at:])
    assert join, s[at:at + 100]
    left, at = parse_term(s, at + len(join[0]))
    right, at = parse_term(s, at)
    proof = re.match(r"\s+rfl", s[at:])
    assert proof, s[at:at + 100]
    return ("join", int(join[1]), left, right), at + len(proof[0])


def table_tree(text: str) -> dict:
    rows = list(ROW.finditer(text))
    table = {}
    for row in rows:
        term, end = parse_term(row[4])
        assert end == len(row[4])
        table[row[1]] = term
    active, cached = set(), {}

    def flatten(term):
        if term[0] == "ref":
            name = term[1]
            assert name not in active, "cyclic Segment table"
            if name not in cached:
                active.add(name)
                cached[name] = flatten(table[name])
                active.remove(name)
            return cached[name]
        if term[0] == "leaf":
            return term[2]
        values = flatten(term[2]) + flatten(term[3])
        assert len(values) == term[1]
        return values

    atoms = flatten(("ref", "atomBlock0to1926"))
    for row in rows:
        assert len(flatten(("ref", row[1]))) == int(row[3]) - int(row[2])
    return {"atoms": atoms, "declarations": len(rows),
            "leaf_declarations": sum(row[5] == "leaf" for row in rows),
            "join_declarations": sum(row[5] == "join" for row in rows),
            "atom_count": len(atoms),
            "atom_sequence_sha256": hashlib.sha256("\n".join(atoms).encode()).hexdigest()}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repository", type=Path, default=Path("e107"))
    ap.add_argument("--candidate-commit")
    ap.add_argument("--candidate-path", default=PEER_PATH)
    ap.add_argument("--trusted-lint-workspace", type=Path, default=Path("e107-local-df99/current-lint-isolated-v2"))
    ap.add_argument("--request", type=Path, default=Path("audit/root-compaction-df99-review/group0-request-before-root.json"))
    ap.add_argument("--output", type=Path, default=Path("audit/root-compaction-df99-review/prepared"))
    args = ap.parse_args()
    repo, prior, output = args.repository.resolve(), args.trusted_lint_workspace.resolve(), args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    assertions = []

    def check(name: str, condition: bool, detail=None):
        assertions.append({"check": name, "passed": bool(condition), "detail": detail})
        if not condition:
            raise AssertionError(name)

    report = {"schema": "independent-root-review-v1", "reviewer_session": SESSION,
              "author_session": "sess-20261214-0409-8f15",
              "scope": "Read-only peer Root dependency review for df99-owned Group0",
              "started_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
              "original_commit": ORIGINAL_COMMIT, "original_path": ORIGINAL_PATH,
              "candidate_commit": args.candidate_commit, "candidate_path": args.candidate_path,
              "upstream_linter_commit": UPSTREAM,
              "lean_executed": False, "canonical_lean_accepted": False,
              "kernel_replayed": False, "group0_closed": False,
              "assertions": assertions}
    try:
        original_raw = git_read(repo, ORIGINAL_COMMIT, ORIGINAL_PATH)
        original = original_raw.decode("utf-8")
        report["original"] = identity(original_raw)
        check("original authenticated SHA256", report["original"]["sha256"] == ORIGINAL_SHA256)
        lint_raw = (prior / "tools/lint.py").read_bytes()
        check("current linter authenticated SHA256", identity(lint_raw)["sha256"] == LINT_SHA256)
        scan, head_re = trusted_lexer(lint_raw.decode())
        rows = list(ROW.finditer(original))
        leaves = [row for row in rows if row[5] == "leaf"]
        joins = [row for row in rows if row[5] == "join"]
        check("exact original atom table counts", (len(rows), len(leaves), len(joins)) == (255, 128, 127))
        transformations = []
        for leaf in leaves:
            occurrences = list(re.finditer(r"\b" + leaf[1] + r"\b", original))
            parents = [row for row in joins if re.search(r"\b" + leaf[1] + r"\b", row[4])]
            check(f"single use and sole join parent: {leaf[1]}", len(occurrences) == 2 and len(parents) == 1)
            transformations.append({"name": leaf[1], "parent": parents[0][1],
                                    "original_line": original.count("\n", 0, leaf.start()) + 1,
                                    "rhs_sha256": hashlib.sha256(leaf[4].encode()).hexdigest(),
                                    "leaf_length": int(leaf[3]) - int(leaf[2])})
        # Compute only an in-memory expected text for comparison. No Lean source is authored.
        leaf_names = {row[1]: row for row in leaves}
        kept = "".join(line for line in original.splitlines(keepends=True)
                       if not any(line == row[0] for row in leaves))
        substitutions = re.compile(r"\b(?:" + "|".join(map(re.escape, leaf_names)) + r")\b")
        expected = substitutions.sub(lambda m: "(" + leaf_names[m[0]][4] + ")", kept)
        original_inventory = inventory(original, scan, head_re)
        expected_inventory = inventory(expected, scan, head_re)
        check("original and in-memory expected lexical errors empty", not original_inventory["lexical_errors"] and not expected_inventory["lexical_errors"])
        check("actual local definition count 410 to 282", (original_inventory["local_definition_count"], expected_inventory["local_definition_count"]) == (410, 282))
        original_tree, expected_tree = table_tree(original), table_tree(expected)
        check("in-memory transformation preserves all 1926 atoms and order", original_tree["atoms"] == expected_tree["atoms"] and original_tree["atom_count"] == 1926)
        check("all 127 join declarations retained", expected_tree["join_declarations"] == 127 and expected_tree["leaf_declarations"] == 0)
        report["definition_counts"] = {"original": 410, "expected_after_inlining": 282}
        report["in_memory_expected_identity"] = identity(expected.encode())
        report["atom_table"] = {k: v for k, v in expected_tree.items() if k != "atoms"}
        save_json(output / "transformations.json", transformations)
        save_json(output / "original-declarations.json", original_inventory)
        request = json.loads(args.request.read_text())
        downstream = [x for x in request["stages"] + request["validation_sources"] if x["id"] != "root"]
        dependencies = []
        for source in downstream:
            raw = git_read(repo, ORIGINAL_COMMIT, source["source_path"])
            check(f"pinned downstream unchanged: {source['id']}", identity(raw)["sha256"] == source["sha256"])
            matches = sorted(set(substitutions.findall(raw.decode())))
            check(f"no removed private dependency: {source['id']}", not matches)
            dependencies.append({"id": source["id"], "source_path": source["source_path"],
                                 **identity(raw), "removed_name_references": matches})
        check("all nine Group0 downstream source boundaries checked", len(dependencies) == 9)
        report["downstream"] = dependencies
        if args.candidate_commit is None:
            report["status"] = "PREPARED_WAITING_FOR_PEER_SOURCE"
            return 0

        candidate_raw = git_read(repo, args.candidate_commit, args.candidate_path)
        candidate = candidate_raw.decode()
        report["candidate"] = identity(candidate_raw)
        if candidate != expected:
            (output / "unexpected-diff.patch").write_text("".join(difflib.unified_diff(
                expected.splitlines(keepends=True), candidate.splitlines(keepends=True),
                fromfile="in-memory-exact-leaf-inlining", tofile="immutable-peer-candidate")))
        check("peer source exactly equals deletion and single-parent inlining", candidate == expected)
        # Independent reverse traversal: consume retained candidate lines, uninline in
        # their parent, and restore original private declarations at original positions.
        candidate_lines = iter(candidate.splitlines(keepends=True))
        reverse = []
        for old_line in original.splitlines(keepends=True):
            is_leaf = next((row for row in leaves if row[0] == old_line), None)
            if is_leaf:
                reverse.append(is_leaf[0])
                continue
            line = next(candidate_lines)
            for row in leaves:
                if re.search(r"\b" + row[1] + r"\b", old_line):
                    value = "(" + row[4] + ")"
                    check(f"unique reverse inline occurrence: {row[1]}", line.count(value) == 1)
                    line = line.replace(value, row[1], 1)
            reverse.append(line)
        check("no extra candidate lines", next(candidate_lines, None) is None)
        check("exact byte reversible transformation", "".join(reverse).encode() == original_raw)
        candidate_inventory = inventory(candidate, scan, head_re)
        retained_original = [d for d in original_inventory["declarations"] if d["name"] not in leaf_names]
        check("every retained declaration header unchanged", retained_original == candidate_inventory["declarations"])
        check("actual candidate definition count is 282", candidate_inventory["local_definition_count"] == 282)
        check("candidate has no lexer errors", not candidate_inventory["lexical_errors"])
        clean_candidate, _ = scan(candidate)
        check("no sorry admit axiom tokens in compiled source", re.search(r"\b(?:sorry|admit|axiom)\b", clean_candidate) is None)
        candidate_tree = table_tree(candidate)
        check("candidate tree parses independently and preserves all atom values", candidate_tree["atoms"] == original_tree["atoms"])
        save_json(output / "candidate-declarations.json", candidate_inventory)
        report["signature_evidence"] = [d for d in candidate_inventory["declarations"] if d["name"] in ("H1", "H2", "H3", "H4", "main")]

        prior_audit = json.loads((prior / "audit.json").read_text())
        check("pinned prior linter audit uses exact canonical commit", prior_audit["upstream_commit"] == UPSTREAM)
        isolated = output / "lint-workspace"
        isolated.mkdir(exist_ok=True)
        trusted_inputs = []
        for item in prior_audit["trusted_inputs"]:
            path = item["path"]
            raw = (prior / path).read_bytes()
            check(f"trusted input exact identity: {path}", identity(raw) == {k: item[k] for k in ("bytes", "sha256", "git_blob")})
            target = isolated / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(raw)
            trusted_inputs.append(item)
        report["trusted_linter_inputs"] = trusted_inputs
        for stage in prior_audit["stages"]:
            raw = candidate_raw if stage["id"] == "root" else (prior / stage["submission_path"]).read_bytes()
            if stage["id"] != "root":
                check(f"staged downstream exact identity: {stage['id']}", identity(raw) == stage["source"])
            target = isolated / stage["submission_path"]
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(raw)
        lint_results = []
        for stage in prior_audit["stages"]:
            argv = [sys.executable, "-I", "tools/lint.py", stage["submission_path"], "data/catalog.json"]
            start = time.monotonic()
            result = subprocess.run(argv, cwd=isolated, capture_output=True, timeout=125, check=False)
            elapsed = time.monotonic() - start
            stdout_path, stderr_path = f"{stage['id']}.stdout", f"{stage['id']}.stderr"
            (output / stdout_path).write_bytes(result.stdout)
            (output / stderr_path).write_bytes(result.stderr)
            verdict = json.loads(result.stdout)
            record = {"stage": stage["id"], "argv": argv, "cwd": str(isolated),
                      "exit_code": result.returncode, "elapsed_seconds": elapsed,
                      "stdout": stdout_path, "stderr": stderr_path,
                      "stdout_identity": identity(result.stdout), "stderr_identity": identity(result.stderr), "verdict": verdict}
            lint_results.append(record)
            report["linter_runs"] = lint_results
            check(f"unmodified current lint passes: {stage['id']}", result.returncode == 0 and result.stderr == b"" and verdict.get("ok") is True and verdict.get("errors") == [])
            prior_verdict = stage["checks"]["current"]["verdict"]
            exact_fields = [k for k in prior_verdict if k not in ("ok", "errors")]
            check(f"all current linter contract fields unchanged: {stage['id']}", all(verdict.get(k) == prior_verdict[k] for k in exact_fields))
        check("six unmodified current linter stages completed", len(lint_results) == 6)
        check("authenticated linter unchanged after execution", identity((isolated / "tools/lint.py").read_bytes())["sha256"] == LINT_SHA256)
        report["status"] = "STATIC_TRANSFORMATION_AND_CURRENT_LINT_PASS_NATIVE_GATE_PENDING"
        return 0
    except Exception as exc:
        report["status"] = "REVIEW_FAILED"
        report["exception"] = repr(exc)
        return 1
    finally:
        report["finished_utc"] = dt.datetime.now(dt.timezone.utc).isoformat()
        report["passed_checks"] = sum(x["passed"] for x in assertions)
        report["failed_checks"] = sum(not x["passed"] for x in assertions)
        report["review_script"] = identity(Path(__file__).read_bytes())
        save_json(output / "report.json", report)
        print(json.dumps({"status": report.get("status"), "passed_checks": report["passed_checks"],
                          "failed_checks": report["failed_checks"], "report": str(output / "report.json")}, indent=2))


if __name__ == "__main__":
    raise SystemExit(main())

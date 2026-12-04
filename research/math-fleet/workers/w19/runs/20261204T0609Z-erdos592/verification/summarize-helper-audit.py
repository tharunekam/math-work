"""Summarize native helper checks without claiming an official problem verdict."""

import ast
import datetime
import hashlib
import json
from pathlib import Path
import re
import sys


BASE = Path(__file__).resolve().parent
MODULE = sys.argv[1]
COUNT = int(sys.argv[2])
if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", MODULE) or COUNT < 1:
    raise SystemExit("Expected an owned module name and positive audit count")

source = BASE / "scratch-modules" / f"{MODULE}.lean"
audit_source = BASE / "scratch-modules" / f"{MODULE}Audit.lean"
core = json.loads((BASE / "results" / MODULE / "receipt.json").read_text())
audit = json.loads((BASE / "results" / f"{MODULE}Audit" / "receipt.json").read_text())
assert core["exit_status"] == audit["exit_status"] == 0
assert core["source_unchanged"] and audit["source_unchanged"]
assert core["stdout"] == core["stderr"] == ""
assert hashlib.sha256(source.read_bytes()).hexdigest() == core["source_sha256"]
assert hashlib.sha256(audit_source.read_bytes()).hexdigest() == audit["source_sha256"]

# Reuse the unchanged official linter's pure comment lexer. Importing that script
# normally would run its command-line gate, so extract only this function's AST.
lint_path = BASE / "official" / "tools" / "lint.py"
lint_bytes = lint_path.read_bytes()
lint_tree = ast.parse(lint_bytes, filename=str(lint_path))
lexer = next(node for node in lint_tree.body
             if isinstance(node, ast.FunctionDef) and node.name == "strip_comments")
scope = {"errors": []}
exec(compile(ast.Module(body=[lexer], type_ignores=[]), str(lint_path), "exec"), scope)
code = scope["strip_comments"](source.read_text())
audit_code = scope["strip_comments"](audit_source.read_text())
assert not scope["errors"], scope["errors"]
forbidden = re.findall(r"\b(?:sorry|admit|axiom|axioms|unsafe|native_decide|partial)\b", code)
assert not forbidden, forbidden

expected = re.findall(r"^#print axioms (\S+)\s*$", audit_code, re.MULTILINE)
assert len(expected) == len(set(expected)) == COUNT
reports = {}
pattern = re.compile(
    r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
    re.MULTILINE,
)
matches = list(pattern.finditer(audit["stdout"]))
assert len(matches) == COUNT
for match in matches:
    name, entries = match.groups()
    assert name not in reports
    reports[name] = [entry.strip() for entry in (entries or "").split(",") if entry.strip()]
assert set(reports) == set(expected)
allowed = {"propext", "Classical.choice", "Quot.sound"}
assert all(set(entries) <= allowed for entries in reports.values())

summary = {
    "status": "VERIFIED_HELPER_MODULE",
    "module": MODULE,
    "source_sha256": core["source_sha256"],
    "audit_source_sha256": audit["source_sha256"],
    "compiler": core["compiler"],
    "formal_conjectures_commit": core["formal_conjectures_commit"],
    "mathlib_commit": core["mathlib_commit"],
    "compile_exit_status": 0,
    "compile_output_empty": True,
    "audit_exit_status": 0,
    "declaration_count": COUNT,
    "axiom_reports": reports,
    "forbidden_code_tokens": forbidden,
    "comment_lexer": "Unchanged strip_comments from official/tools/lint.py",
    "comment_lexer_source_sha256": hashlib.sha256(lint_bytes).hexdigest(),
    "official_root_check": False,
    "whole_erdos592_solved": False,
    "completed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
}
path = BASE / "results" / MODULE / "audit-summary.json"
path.write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps({key: value for key, value in summary.items() if key != "axiom_reports"}, indent=2))

#!/usr/bin/env python3
"""Exercise only the reviewed ownership selector against temporary ledgers."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import tempfile


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("--row", type=int, required=True)
    parser.add_argument("--base", type=int, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    data = args.source.read_bytes()
    tree = ast.parse(data, filename=str(args.source))
    selected = []
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name in {"require", "assert_current_claim"}:
            selected.append(node)
        elif isinstance(node, ast.Assign) and all(isinstance(x, ast.Name) and x.id in {"SESSION", "CLAIM"} for x in node.targets):
            selected.append(node)
    assert sum(isinstance(x, ast.FunctionDef) for x in selected) == 2
    env = {"re": re}
    exec(compile(ast.Module(body=selected, type_ignores=[]), str(args.source), "exec"), env)
    own = "sess-20261214-0607-026b"
    foreign = "sess-20261214-0749-peer"
    claim = f"h3_ordinary{args.base}_row{args.row}_segmented_026b"
    assert env["SESSION"] == own and env["CLAIM"] == claim
    other_row = 700 if args.row == 698 else 698
    other_base = 22133 if args.row == 698 else 14437
    other_claim = f"h3_ordinary{other_base}_row{other_row}_segmented_026b"
    timestamp = "2026-12-14 07:50:00 UTC"
    own_line = f"{claim}: CLAIMED({own}, {timestamp})"
    foreign_line = f"{claim}: CLAIMED({foreign}, {timestamp})"
    cases = [
        ("own_latest_task_first", own_line, True),
        ("own_latest_status_first", f"CLAIMED({own}, {timestamp}) — `{claim}`", True),
        ("own_latest_table", f"| `{claim}` | CLAIMED({own}, {timestamp}) | active |", True),
        ("foreign_takeover_separate_paragraph", own_line + "\n\n" + foreign_line, False),
        ("foreign_takeover_same_paragraph", own_line + "\n" + foreign_line, False),
        ("open_release", own_line + f"\n{claim}: OPEN", False),
        ("proved_release", own_line + f"\n{claim}: PROVED({own})", False),
        ("released", own_line + f"\n{claim}: RELEASED({own})", False),
        ("proved_slash_released", own_line + f"\n{claim}: PROVED/RELEASED({own})", False),
        ("other_row_later_claim", own_line + f"\n{other_claim}: CLAIMED({foreign}, {timestamp})", True),
        ("other_row_later_open", own_line + f"\n{other_claim}: OPEN", True),
        ("other_row_incidental_target_note", own_line + f"\n{other_claim}: CLAIMED({foreign}, {timestamp}) — preserve row{args.row} ownership", True),
        ("missing_own_claim", f"{other_claim}: CLAIMED({own}, {timestamp})", False),
        ("foreign_then_own", foreign_line + "\n" + own_line, True),
        ("incidental_root_open", own_line + f"\nRoot remains OPEN; row{args.row} proof work continues.", True),
        ("incidental_root_open_with_task", own_line + f"\nRoot remains OPEN; `{claim}` proof work continues.", True),
        ("plain_row_open_release", own_line + f"\nrow{args.row}: OPEN", False),
        ("plain_row_foreign_takeover", own_line + f"\nrow{args.row}: CLAIMED({foreign}, {timestamp})", False),
        ("missing_timestamp", f"{claim}: CLAIMED({own}, )", False),
        ("task_substring_is_not_exact_claim", f"{claim}_other: CLAIMED({own}, {timestamp})", False),
        ("two_owner_tokens_ambiguous", own_line + f"; CLAIMED({foreign}, {timestamp})", False),
        ("other_status_first_note_cannot_reauthorize", own_line + "\n" + foreign_line +
         f"\nCLAIMED({own}, {timestamp}) — `{other_claim}`; preserve `{claim}` ownership", False),
        ("other_table_note_cannot_reauthorize", own_line + "\n" + foreign_line +
         f"\n| `{other_claim}` | CLAIMED({own}, {timestamp}) | preserve `{claim}` ownership |", False),
        ("other_task_first_note_cannot_reauthorize", own_line + f"\n{claim}: OPEN\n" +
         f"{other_claim}: CLAIMED({own}, {timestamp}); preserve `{claim}` ownership", False),
    ]
    results = []
    with tempfile.TemporaryDirectory(prefix=f"ownership-{args.row}-", dir=args.output.parent) as tmp:
        repo = Path(tmp)
        for name, ledger, expected in cases:
            (repo / "SWARM_STATE.md").write_text(ledger + "\n")
            error = None
            try:
                env["assert_current_claim"](repo)
                actual = True
            except RuntimeError as exc:
                actual = False
                error = str(exc)
            results.append({"name": name, "expected_authorized": expected,
                            "actual_authorized": actual, "passed": actual == expected,
                            "diagnostic": error})
    report = {"schema": "e1052-independent-ownership-guard-review-v1", "row": args.row,
              "source": str(args.source), "source_sha256": hashlib.sha256(data).hexdigest(),
              "scope": "Isolated ledger parser only; no Git, Lean, proof generation or branch mutation",
              "cases": results, "passed": all(x["passed"] for x in results)}
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"passed": report["passed"], "cases": len(results),
                      "failures": [x for x in results if not x["passed"]]}, indent=2))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

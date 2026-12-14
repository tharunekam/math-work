"""Inline exactly 128 once-used private Segment.leaf values; preserve all other bytes.

The retained Segment.join tree, all data, public declarations, proof bodies and
original credit comments stay unchanged after unfolding the deleted definitions.
This is a source transformation, not a Lean acceptance or kernel receipt.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re


ORIGINAL_SHA256 = "e75848b7f627a9191da6bddb32df06ed577527ff3f27bee609d4b94183befb08"
LEAF = re.compile(r"^private def (atomBlock[0-9]+to[0-9]+) : Segment Atom := (Segment\.leaf [^\n]+)\n", re.M)
JOIN = re.compile(r"^private def (atomBlock[0-9]+to[0-9]+) : Segment Atom := Segment\.join [^\n]+\n", re.M)


def fingerprint(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def transform(original):
    assert fingerprint(original)["sha256"] == ORIGINAL_SHA256, "Wrong frozen root source"
    text = original.decode("utf-8")
    leaves = list(LEAF.finditer(text))
    assert len(leaves) == 128
    remaining = LEAF.sub("", text)
    unchanged = remaining
    changes = []
    for match in leaves:
        name, body = match.groups()
        token = re.compile(r"\b" + name + r"\b")
        assert len(token.findall(text)) == 2, "Leaf is not used exactly once: " + name
        uses = list(token.finditer(remaining))
        assert len(uses) == 1
        pos = uses[0].start()
        start, end = remaining.rfind("\n", 0, pos) + 1, remaining.find("\n", pos) + 1
        parent = remaining[start:end]
        parent_match = JOIN.fullmatch(parent)
        assert parent_match is not None, "Use is not a private Segment.join declaration"
        replacement = "(" + body + ")"
        remaining = token.sub(lambda _: replacement, remaining)
        changes.append({"name": name, "parent": parent_match.group(1),
                        "original_line": text.count("\n", 0, match.start()) + 1,
                        "declaration": match.group(0), "replacement": replacement})
    assert len({row["parent"] for row in changes}) == 64
    assert not LEAF.findall(remaining)
    assert len(JOIN.findall(remaining)) == len(JOIN.findall(text)) == 127
    # Exact inverse of the inlining, followed by reinserting original lines,
    # proves that every other source byte is preserved by this transformation.
    reverse = remaining
    for row in reversed(changes):
        lines = reverse.splitlines(keepends=True)
        parents = [i for i, line in enumerate(lines)
                   if line.startswith("private def " + row["parent"] + " : Segment Atom := ")]
        assert len(parents) == 1
        i = parents[0]
        assert lines[i].count(row["replacement"]) == 1
        lines[i] = lines[i].replace(row["replacement"], row["name"], 1)
        reverse = "".join(lines)
    assert reverse == unchanged
    lines = reverse.splitlines(keepends=True)
    for row in changes:
        lines.insert(row["original_line"] - 1, row["declaration"])
    assert "".join(lines).encode("utf-8") == original
    result = remaining.encode("utf-8")
    report = {"schema": "e107-root-private-leaf-inlining-v1",
              "session": "sess-20261214-0409-8f15",
              "claim_commit": "1325e4fc33c20f01bfadf284f5ed6b719915321f",
              "original_source": fingerprint(original), "adapted_source": fingerprint(result),
              "private_leaf_declarations_inlined": 128, "changed_private_join_declarations": 64,
              "retained_private_join_declarations": 127, "exact_inverse_passed": True,
              "all_other_source_bytes_unchanged": True, "new_axioms": 0,
              "lean_or_kernel_execution": False,
              "changes": [{key: row[key] for key in ("name", "parent", "original_line")}
                          for row in changes]}
    return result, report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    result, report = transform(args.source.read_bytes())
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(result)
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: value for key, value in report.items() if key != "changes"}, indent=2))

#!/usr/bin/env python3
"""Preview index-only refinements of the E107 four-range packet.

Outputs are uncompiled proposals. Only a chosen branch and its prerequisites
are emitted. No certificate, solver, selector, or trie changes. Optional static
lint uses proposed local prerequisites, not an upstream registration claim.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

AREA = Path(__file__).resolve().parent
ROOT_ID = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1"
RANGES = ((0, 256), (256, 512), (512, 768), (768, 990))
SOURCE = {
    "repository": "tharunekam/math-work",
    "commit": "5f7caee863704c244145fe84a90e180e76212c8d",
    "path": "verification/e107-reduced-9538/one-split/sess-20261209-0333-bdd2/registered/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.lean",
    "bytes": 413309,
    "git_blob": "e846137a754b69cb4dfec5e82ffae9845a6d5c78",
    "sha256": "26ecbd332c473bb4bc3ac52147a44ca009ea9d33ae599e022a9a804675afb3cb",
}
WINDOW_BLOCK = re.compile(
    r"(?:^set_option maxHeartbeats 0 in\nset_option maxRecDepth 131072 in\n)?"
    r"^private theorem e107Window_(?P<lo>\d+)_(?P<hi>\d+) : "
    r"E107Window e107DispatchCase (?P<start>\d+) (?P<count>\d+) :="
    r"[^\n]*(?:\n[ \t]+[^\n]*)*", re.MULTILINE)


def namespace(rid: str) -> str:
    return "OMA.R_" + rid.replace(".", "_")


def module(rid: str) -> str:
    return "OMAReductions.R_" + rid.replace(".", "_")


OPEN_PRIVATE = (
    "open private OMA.E107CompactProof.E107Window "
    "OMA.E107CompactProof.e107DispatchCase "
    "OMA.E107CompactProof.e107WindowJoin from " + module(ROOT_ID))


def describe(raw: bytes) -> dict:
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()}


def write(root: Path, path: str, raw: bytes) -> None:
    dest = root / path
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(raw)


def split_window(lo: int, hi: int) -> list[tuple[int, int]]:
    """Split into 2-4 positive blocks, retaining 32 boundaries when possible."""
    size = hi - lo
    if size < 2:
        raise ValueError("A singleton is the smallest index-only obligation")
    wanted = (size + 3) // 4
    width = 1 << (wanted - 1).bit_length()
    windows = [(start, min(start + width, hi)) for start in range(lo, hi, width)]
    assert 2 <= len(windows) <= 4
    assert windows[0][0] == lo and windows[-1][1] == hi
    assert all(a < b for a, b in windows)
    assert all(windows[i][1] == windows[i + 1][0] for i in range(len(windows) - 1))
    return windows


def address_nodes(address: list[int]) -> list[dict]:
    parent, windows, nodes = ROOT_ID, list(RANGES), []
    for number in address:
        if not 1 <= number <= len(windows):
            raise ValueError(f"H{number} absent; this node has {len(windows)} children")
        lo, hi = windows[number - 1]
        children = split_window(lo, hi)
        rid = f"{parent}.H{number}.R1"
        nodes.append({"parent": parent, "hypothesis": number, "id": rid,
                      "start": lo, "end": hi, "children": children})
        parent, windows = rid, children
    return nodes


def joined(windows: list[tuple[int, int]], index: int = 0) -> str:
    if index == len(windows) - 1:
        return f"h{index + 1}"
    lo, hi = windows[index]
    return (f"(e107WindowJoin (s := {lo}) (n := {hi - lo}) "
            f"(m := {windows[-1][1] - hi}) h{index + 1} {joined(windows, index + 1)})")


def reducer(node: dict) -> str:
    windows = node["children"]
    hypotheses = "\n\n".join(
        f"/-- The unchanged checks in [{lo}, {hi}). -/\n"
        f"def H{k} : Prop := E107Window e107DispatchCase {lo} {hi - lo}"
        for k, (lo, hi) in enumerate(windows, 1))
    chain = " → ".join(f"H{k}" for k in range(1, len(windows) + 1))
    names = " ".join(f"h{k}" for k in range(1, len(windows) + 1))
    ns = namespace(node["id"])
    target = namespace(node["parent"]) + f".H{node['hypothesis']}"
    return f"""import {module(node['parent'])}

/- Proposed index-only refinement of a parent finite interval. -/
{OPEN_PRIVATE}

namespace {ns}
open OMA.E107CompactProof

{hypotheses}

theorem main : {chain} → {target} := by
  intro {names}
  change E107Window e107DispatchCase {node['start']} {node['end'] - node['start']}
  exact {joined(windows)}

end {ns}
"""


def source_blocks(raw: bytes) -> list[dict]:
    actual = describe(raw)
    assert all(actual[k] == SOURCE[k] for k in ("bytes", "sha256", "git_blob")), actual
    blocks = []
    for match in WINDOW_BLOCK.finditer(raw.decode()):
        lo, hi = int(match["lo"]), int(match["hi"])
        assert lo == int(match["start"]) and hi - lo == int(match["count"])
        blocks.append({"lo": lo, "hi": hi, "source": match[0]})
    assert len(blocks) == 61, len(blocks)
    leaves = [(b["lo"], b["hi"]) for b in blocks if "decide +kernel" in b["source"]]
    assert leaves == [(n, min(n + 32, 990)) for n in range(0, 990, 32)]
    return blocks


def child_proof(rid: str, number: int, lo: int, hi: int,
                blocks: list[dict]) -> tuple[str, bool]:
    reused = any(b["lo"] == lo and b["hi"] == hi for b in blocks)
    if reused:
        body = "\n\n".join(b["source"] for b in blocks if lo <= b["lo"] and b["hi"] <= hi)
    else:
        assert hi - lo <= 32
        body = ("set_option maxHeartbeats 0 in\nset_option maxRecDepth 131072 in\n"
                f"private theorem e107Window_{lo}_{hi} : E107Window e107DispatchCase {lo} {hi-lo} "
                ":= by decide +kernel")
    text = f"""import {module(rid)}

/- Uncompiled proposal: unchanged predicate, interval [{lo}, {hi}). -/
{OPEN_PRIVATE}

namespace OMA.E107CompactProof

{body}

end OMA.E107CompactProof

theorem OMA.solution : {namespace(rid)}.H{number} :=
  OMA.E107CompactProof.e107Window_{lo}_{hi}
"""
    return text, reused


def frontier_plan() -> list[dict]:
    frontier, plan, reducers = list(RANGES), [], 0
    while True:
        sizes = [hi - lo for lo, hi in frontier]
        plan.append({"contracts": len(frontier), "case_count": sum(sizes),
                     "sizes": {str(n): sizes.count(n) for n in sorted(set(sizes))},
                     "additional_reducers": reducers})
        assert sum(sizes) == 990
        if max(sizes) == 1:
            assert frontier == [(n, n + 1) for n in range(990)]
            return plan
        reducers += sum(n > 1 for n in sizes)
        frontier = [part for lo, hi in frontier
                    for part in (split_window(lo, hi) if hi-lo > 1 else [(lo, hi)])]


def run_lint(out: Path, base: Path, files: dict[str, str]) -> dict:
    """Use symlinks to avoid duplicating prerequisite sources or the catalog."""
    fixture = out / "lint-fixture"
    fixture.mkdir(exist_ok=True)
    for name in ("tools", "data"):
        source, dest = base / name, fixture / name
        assert source.is_dir(), source
        if not dest.exists():
            dest.symlink_to(source, target_is_directory=True)
    (fixture / "reductions").mkdir(exist_ok=True)
    for source in sorted((base / "reductions").glob("*.lean")):
        dest = fixture / "reductions" / source.name
        if dest.exists() or dest.is_symlink():
            dest.unlink()
        dest.symlink_to(source)
    results = []
    for path in files:
        dest = fixture / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        if dest.exists() or dest.is_symlink():
            dest.unlink()
        dest.symlink_to(out / path)
    for path in files:
        command = ["python3", "-I", "tools/lint.py", path, "data/catalog.json"]
        result = subprocess.run(command, cwd=fixture, capture_output=True, text=True)
        verdict = json.loads(result.stdout)
        results.append({"path": path, "command": command, "exit_code": result.returncode,
                        "verdict": verdict, "stderr": result.stderr})
        assert result.returncode == 0 and verdict["ok"] is True, verdict
    return {"scope": "local fixture containing proposed prerequisites", "results": results}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--address", default="1", help="Hypothesis choices, e.g. 1 or 1.2 or 4.4")
    parser.add_argument("--original", type=Path, default=AREA / "Original.lean")
    parser.add_argument("--emit", action="store_true", help="Write a local uncompiled preview")
    parser.add_argument("--lint-base", type=Path, help="Optional pinned fixture with tools/data/reductions")
    args = parser.parse_args()
    if not re.fullmatch(r"[1-4](?:\.[1-4])*", args.address):
        parser.error("--address must be dot-separated choices 1 through 4")
    nodes = address_nodes([int(n) for n in args.address.split(".")])
    plan = {"address": args.address, "nodes": nodes, "frontiers": frontier_plan(), "source": SOURCE,
            "native_compile": "not_run", "stock_check": "not_run",
            "static_lint": "not_run", "publication": "not_submitted"}
    if args.emit:
        blocks = source_blocks(args.original.read_bytes())
        out = AREA / "subdivision-preview" / args.address.replace(".", "-")
        files = {f"reductions/{n['id']}.lean": reducer(n) for n in nodes}
        last, plan["proof_blocks"] = nodes[-1], []
        for k, (lo, hi) in enumerate(last["children"], 1):
            path = f"proofs/{last['id']}.H{k}.lean"
            text, reused = child_proof(last["id"], k, lo, hi, blocks)
            files[path] = text
            plan["proof_blocks"].append({"path": path, "original_blocks_reused_verbatim": reused})
        for path, text in files.items():
            write(out, path, text.encode())
        if args.lint_base:
            plan["static_lint"] = run_lint(out, args.lint_base.resolve(), files)
        plan["files"] = {path: describe(text.encode()) for path, text in files.items()}
        write(out, "manifest.json", (json.dumps(plan, indent=2) + "\n").encode())
        plan = {"preview": str(out), "frontiers": plan["frontiers"], "files": plan["files"],
                "static_lint": "not_run" if not args.lint_base else "passed with proposed prerequisites"}
    print(json.dumps(plan, indent=2))


if __name__ == "__main__":
    main()
